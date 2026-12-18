"""Exact finite error certificate for any supplied permutation fit.
Exponential in m. No dependence on SDP convergence or the hidden states.
The caller must supply a valid upper bound on the number of edited rows.
"""
from bench import *
from fractions import Fraction

def certificate(T,w,v,y,edges,r,B):
    """Return training mismatches, grid numerator and the raw bound for t=1."""
    def require(condition, message):
        if not condition:
            raise ValueError(message)
    def integer(x):
        return isinstance(x,(int,np.integer)) and not isinstance(x,(bool,np.bool_))
    require(integer(r) and integer(B), 'r and B must be integers')
    r,B=int(r),int(B)
    T,w,v,y,edges=map(np.asarray,(T,w,v,y,edges))
    require(all(x.dtype.kind in 'iu' for x in (T,w,y,edges)), 'Integer tables required')
    require(T.ndim==3 and T.shape[0]==3, 'Expected three families')
    m,q=T.shape[1:]
    require(2<=m<=16 and q>=2 and q%2==0, 'Expected 2 to 16 actions and an even state count')
    require(np.all(np.sort(T,axis=2)==np.arange(q)), 'Expected permutations')
    require(w.ndim==2 and w.shape[1]==3 and 0<len(w)<m**3, 'Empty training or test set')
    require(0<=B<=len(w)*q//2, 'Edit budget outside the label count')
    require(v.shape==y.shape==(len(w),q) and v.dtype.kind=='b', 'Invalid mask dimensions or type')
    require(np.all(2*v.sum(1)==q), 'Each string must use exactly half the starts')
    require(np.all(y[~v]==-1) and np.all((y[v]>=0)&(y[v]<q)), 'Invalid endpoint or missing value')
    require(edges.ndim==3 and edges.shape[0]==2 and edges.shape[2]==2 and
            r>0 and len(w)==4*r*edges.shape[1] and not edges.shape[1]%m, 'Invalid panel shape')
    require(all(np.all((x>=0)&(x<m)) for x in (w,edges)), 'Action out of range')
    T,w,edges=(x.astype(np.intp,copy=False) for x in (T,w,edges))
    require(len(set(map(tuple,w)))==len(w), 'Repeated triple')
    require(all((np.bincount(a,minlength=m)==len(w)//m).all() for a in w.T), 'Unbalanced schedule')
    dr=edges.shape[1]*r//m
    n=np.arange(m)
    splits=(np.arange(1<<(m-1))[:,None]>>n)&1
    k=splits.sum(1)
    fitted=compose(T,w)
    F=int(np.count_nonzero((y!=fitted)&v))
    cuts=[]
    for side in (0,1):
        mult=np.zeros((len(edges[side]),q),np.int64)
        for a,(i,j) in enumerate(edges[side]):
            start=(a+side*len(edges[side]))*2*r
            for z in range(start,start+2*r,2):
                l,h=w[z:z+2]
                if side==0:
                    require(l[0]==i and h[0]==j and np.array_equal(l[1:],h[1:]), 'Invalid left pair')
                    X,Y=(T[0,w[z+t,0],v[z+t]] for t in (0,1))
                    mult[a,np.intersect1d(X,Y)]+=1
                else:
                    require(l[2]==i and h[2]==j and np.array_equal(l[:2],h[:2]), 'Invalid right pair')
                    require(np.array_equal(v[z],v[z+1]), 'Right masks must agree')
                    mult[a,T[1,l[1],T[0,l[0],v[z]]]]+=1
        cuts.append((splits[:,edges[side,:,0]]^splits[:,edges[side,:,1]])@mult)
    # Check the assumptions on calibration rows, using the fitted tables.
    n0=np.arange(0,len(w)//2,2)
    i,j,k0=w[n0].T
    require((i==j).all() and (np.bincount(k0,minlength=m)==dr).all(), 'Invalid calibration triples')
    for a in n:
        require((v[n0[j==a]].sum(0)*2==dr).all(), 'Invalid calibration masks')
    # A=l/dr, 0<=l<=16dr. Work in units of 1/(m*dr).
    def score(l):
        extra=0
        for c,weight,coef in zip(cuts,[2,3],[l-2,l]):
            extra+=2*int((2*weight*k[:,None]*(m-k[:,None])*dr-m*coef*c).max(0).sum())
        return (l*(B+F)*m+extra,l)
    cost,best=min(score(l) for l in range(2,16*dr+1))
    return F,best,Fraction(cost,m*m*dr*q)

def run(path):
    with open(path,'x') as f:
        for seed in range(18091,18097):
            P,ds=tasks(seed,False)
            (w,v),edges,r=ds['paired']
            for case in ('clean','swap1','swap5','replace','coherent'):
                y=noisy(P,w,v,case,seed)
                T=refine(w,y,solve(w,y,M,edges,r,'spectral'))
                budget=int(np.sum(v&(y!=compose(P,w))))
                F,a,cert=certificate(T,w,v,y,edges,r,budget)
                # Auditor only. Recover the entire complement by a separate loop.
                train=set(map(tuple,w))
                U=np.array([s for s in product(range(M),repeat=3) if s not in train])
                maps=[]
                for V in (P,T):
                    maps.append(np.array([[V[2,k,V[1,j,V[0,i,x]]] for x in range(Q)] for i,j,k in U]))
                hit=Fraction(int((maps[0]!=maps[1]).sum()),len(U)*Q)
                assert hit<=cert
                print(seed,case,budget,F,a,cert,hit,sep=',',file=f)

if __name__=='__main__':run(sys.argv[1])
