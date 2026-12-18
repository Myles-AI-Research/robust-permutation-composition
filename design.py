"""All generators and estimators use endpoint rows or their public schedule."""
import os
for key in ('MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','BLIS_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
from scipy.optimize import linear_sum_assignment
from collections import defaultdict
from itertools import product

def plan(m,q,d,r,rng,adaptive=None):
    # The last argument, if present, contains only estimated first maps.
    assert q%2==0 and r%4==0 and m>=d*r+d+1
    u=np.arange(m)
    pi=[]
    allowed=np.ones((m,m),bool)
    allowed[u,u]=False
    for _ in range(d):
        a=rng.permutation(m)
        v=np.empty(m,int)
        v[a]=np.roll(a,-1)
        pi.append(v)
        allowed[u,v]=False
    # A regular bipartite complement is unnecessary. Greedy deletion
    # needs minimum degree at least m/2. Use a flow for the larger range.
    from scipy.sparse.csgraph import maximum_flow
    from scipy.sparse import csr_matrix
    caps=np.zeros((2*m+2,2*m+2),np.int32)
    caps[-2,:m]=caps[m:2*m,-1]=d*r
    caps[:m,m:2*m]=allowed
    F=maximum_flow(csr_matrix(caps),2*m,2*m+1)
    assert F.flow_value==m*d*r
    ok=F.flow.toarray()[:m,m:2*m]>0
    P=[]
    for _ in range(d*r):
        _,v=linear_sum_assignment(~ok)
        assert ok[u,v].all()
        P.append(v)
        ok[u,v]=False
    words=[]; masks=[]; edges=[]
    for side in (0,1):
        for l,v in enumerate(pi):
            for j in u:
                edges.append((j,v[j]))
                for z in range(r):
                    h=l*r+z
                    if side==0:
                        k=(j+h)%m
                        words.extend([(j,j,k),(v[j],j,k)])
                        masks.extend([np.arange(q)//(q//2)==bit for bit in ((z//2)%2,z%2)])
                    else:
                        i=P[h][j]
                        words.extend([(i,j,j),(i,j,v[j])])
                        if adaptive is None:
                            mask=rng.permutation(q)<q//2
                        else:
                            mask=adaptive[i]//(q//2)==z%2
                        masks.extend([mask,mask])
    return check(m,np.array(words),np.array(masks)),np.array(edges).reshape(2,d*m,2),r

def check(m,w,v):
    assert len(set(map(tuple,w)))==len(w)
    assert all((np.bincount(a,minlength=m)==len(w)//m).all() for a in w.T)
    assert (v.sum(1)==v.sum(1)[0]).all() and 2*v.sum(1)[0]<=v.shape[1]
    return w,v

def random_design(m,q,n,h,rng):
    s=set(); w=[]
    for _ in range(n//m):
        for retry in range(10000):
            block=list(zip(*[rng.permutation(m) for _ in range(3)]))
            if s.isdisjoint(block): break
        else: raise RuntimeError('schedule')
        w.extend(block);s.update(block)
    return check(m,np.array(w),rng.random((n,q)).argsort(1)<h)

def match(C):
    return linear_sum_assignment(-C)[1]

def compose(T,w):
    a,b,c=w.T
    return np.take_along_axis(T[2,c],np.take_along_axis(T[1,b],T[0,a],1),1)

def evidence(w,y,edges,r,side,m):
    q=y.shape[1]
    M=np.zeros((m*q,m*q))
    for h,(i,j) in enumerate(edges[side]):
        off=2*r*(h+side*len(edges[side]))
        for n in range(off,off+2*r,2):
            a,b=y[n:n+2]
            if side:
                for x in np.flatnonzero(a>=0):
                    M[i*q+a[x],j*q+b[x]]+=1
            else:
                A={z:x for x,z in enumerate(a) if z>=0}
                B={z:x for x,z in enumerate(b) if z>=0}
                for z in A.keys() & B.keys():
                    if (a==z).sum()==(b==z).sum()==1:
                        M[i*q+A[z],j*q+B[z]]+=1
    return M+M.T

def align(M,m,q,method):
    # Return rows indexed by the selected common coordinate.
    N=m*q
    if method=='sdp':
        # Split the block-identity and positive semidefinite constraints.
        # Maximize <M,G>. Use a feasible block polar rounding at the end.
        X=np.eye(N); U=np.zeros_like(X)
        for _ in range(36):
            Z=X-U+M/2
            for i in range(m):
                s=slice(i*q,(i+1)*q)
                Z[s,s]=np.eye(q)
            a,V=np.linalg.eigh(Z+U)
            X=(V*np.maximum(a,0))@V.T
            U+=Z-X
        V=V*np.sqrt(np.maximum(a,0))
    else:
        g=1/np.sqrt(np.maximum(M.sum(1),1))
        V=np.linalg.eigh(g[:,None]*M*g)[1][:,-q:]
    A,_,B=np.linalg.svd(V.reshape(m,q,-1),full_matrices=False)
    H=(A@B).reshape(N,-1)
    G=(H@H.T).reshape(m,q,m,q)
    def candidate(t):
        p=np.array([match(G[t,:,i,:]) for i in range(m)])
        return sum(np.trace(G[t,:,i,:][:,p[i]]) for i in range(m)),p
    return max((candidate(t) for t in range(m)),key=lambda z:z[0])[1]

def solve(w,y,m,edges,r,method):
    q=y.shape[1]
    L,R=[align(evidence(w,y,edges,r,k,m),m,q,method) for k in (0,1)]
    A=L.argsort(1)
    Cinv=R.argsort(1)
    z,x=np.nonzero(y[:len(w)//2:2]>=0)
    n=2*z
    i,j,k=w[n].T
    scores=np.zeros((m,q,q))
    np.add.at(scores,(j,A[i,x],Cinv[k,y[n,x]]),1)
    return np.stack((A,np.array([match(s) for s in scores]),R))

def refine(w,y,T,steps=6):
    # Exact maximum agreement for each family given the other two.
    T=T.copy()
    n,x=np.nonzero(y>=0)
    i,j,k=w[n].T
    z=y[n,x]
    for _ in range(steps):
        for h in (1,0,2):
            A,B,C=T
            a=A[i,x]; b=C.argsort(1)[k,z]
            f,g,t=[(i,x,B.argsort(1)[j,b]),(j,a,b),(k,B[j,a],z)][h]
            S=np.zeros((len(A),A.shape[1],A.shape[1]),int)
            np.add.at(S,(f,g,t),1)
            T[h]=[match(s) for s in S]
    return T

def folded(w,y,m,keep=None,early=False,once=False):
    # Stream paired implications. A conflict witness records a superset
    # of batches supporting a collision, for bounded deletion search.
    q=y.shape[1]; N=m*q
    par=list(range(2*N)); bits=[1<<(i//q) for i in par]
    cause=[0]*(2*N)
    def root(x):
        while x!=par[x]:
            x=par[x]
        return x
    ns,xs=np.nonzero(y>=0)
    rows=[(int(i*q+x),int(j),int(N+k*q+y[n,x]),1<<int(n))
          for n,x,(i,j,k) in zip(ns,xs,w[ns]) if keep is None or keep[n]]
    while True:
        seen={};change=False
        for a,j,b,c in rows:
            for src,dst in ((a,b),(b,a)):
                r=root(src)
                key=(src if once else r,j)
                if key in seen:
                    old,reason=seen[key]
                    u,v=root(old),root(dst)
                    if u!=v:
                        why=cause[u]|cause[v]|reason|c|cause[r]
                        if early and bits[u]&bits[v]:
                            return why
                        u,v=min(u,v),max(u,v)
                        par[v]=u;bits[u]|=bits[v];cause[u]=why
                        change=True
                else: seen[key]=dst,c|cause[r]
        if not change or once: break
    L,R=np.array([root(i) for i in range(2*N)]).reshape(2,m,q)
    f=np.full((2*N,m),-1)
    for a,j,b,c in rows: f[root(a),j]=root(b)
    return L,R,f

def table(F,w):
    L,R,f=F
    i,j,k=w.T
    match=f[L[i],j[:,None]][:,:,None]==R[k,None,:]
    return np.where(match.sum(2)==1,match.argmax(2),-1)

def deletion(w,y,m,mode,rng):
    # One-pass early contradiction detection. All budgets are finite.
    n=len(w); candidates=[]
    def attempt(omit):
        z=folded(w,y,m,np.array([not (omit>>i)&1 for i in range(n)]),True)
        if isinstance(z,int): return z
        pred=table(z,w)
        candidates.append(((pred==y)[y>=0].sum(),z))
        return 0
    if mode=='leave':
        for j in range(n): attempt(1<<j)
    elif mode=='search':
        seen=set()
        def branch(omit,h):
            if omit in seen or len(seen)>=180 or len(candidates)>=6:return
            seen.add(omit)
            conflict=attempt(omit)
            if conflict and h<5:
                ids=[i for i in range(n) if conflict>>i&1 and not omit>>i&1]
                for i in rng.permutation(ids):
                    branch(omit|(1<<int(i)),h+1)
        branch(0,0)
    else:
        for _ in range(80):
            keep=rng.random(n)<.6
            attempt(sum(1<<int(i) for i in np.flatnonzero(~keep)))
    return max(candidates,key=lambda z:z[0])[1] if candidates else None
