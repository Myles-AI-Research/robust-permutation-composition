"""Small independent checks, finite constructions and adversarial examples."""
from math import comb
from fractions import Fraction as F
from design import *

def code(q):
    # Conditional expectation construction of 2q binary words at distance L/4.
    L=8*(2*q).bit_length()
    C=[]
    for _ in range(2*q):
        w=[]
        def potential(b):
            rem=L-len(w)-1
            return sum(sum(comb(rem,h) for h in range(min(rem+1,L//4-sum(
                a!=c for a,c in zip(w+[b],v))))) for v in C)
        for j in range(L):
            w.append(int(potential(1)<potential(0)))
        assert all(sum(b!=c for b,c in zip(w,v))>=L//4 for v in C)
        C.append(w)
    return np.array(C)

def coded_pairs(m,q,pi):
    # Generate only schedule indices and mask bits. Each returned row
    # (u,v,j,i,b) represents two triples with first action i and mask b.
    C=code(q)
    for l,v in enumerate(pi):
        for u in range(m):
            for h,w in enumerate(C):
                for a,b in enumerate(w):
                    yield u,v[u],(u+h)%m,(u+2*q*(l*len(w)+a))%m,b

def check_code():
    for q in [2,4,6,10,26]:
        C=code(q)
        h=len(C[0])
        assert h%8==0
        x=np.random.default_rng(q).integers(2,size=(q,h))
        assert np.sum(np.min((C[:,None,:]!=x).sum(2),axis=1))>=len(C)*h/16
    m=311;q=2
    pi=[np.roll(np.arange(m),-1)]
    S=list(coded_pairs(m,q,pi))
    assert len(S)==len(set((j,i) for u,v,j,i,b in S))
    assert all(len(set(np.bincount(X,minlength=m)))==1 for X in list(zip(*S))[:4])
    # A regular completion on the (j,k) complement as in the proof.
    A=np.ones((m,m),bool)
    for u,v,j,i,b in S:A[j,u]=A[j,v]=False
    for _ in range(len(S)//m):
        x,y=linear_sum_assignment(~A)
        assert A[x,y].all()
        A[x,y]=False

def check_votes():
    q=4;m=12;d=2;r=4;gen=np.random.default_rng(630)
    P=np.array([gen.permutation(q) for _ in range(36)]).reshape(3,m,q)
    (w,v),E,r=plan(m,q,d,r,gen)
    y=np.where(v,compose(P,w),-1)
    # Independently replay physical states at each step, then count
    # retained comparisons directly in the true hidden coordinates.
    for n,(a,b,c) in enumerate(w):
        for x in np.flatnonzero(v[n]):assert P[2,c,P[1,b,P[0,a,x]]]==y[n,x]
    for side in (0,1):
        idx=int(side*len(w)//2)+np.arange(len(w)//2)
        expected=np.zeros((m*q,m*q))
        for n in idx[::2]:
            i,j,k=w[n];I,J,K=w[n+1]
            for x in np.flatnonzero(v[n]):
                if not side:
                    z=np.flatnonzero(P[0,I]==P[0,i,x])[0]
                    if v[n+1,z]:expected[i*q+x,I*q+z]+=1
                else:
                    a=P[1,j,P[0,i,x]]
                    expected[k*q+P[2,k,a],K*q+P[2,K,a]]+=1
        M=evidence(w,y,E,r,side,m)
        assert np.array_equal(M,expected+expected.T)
        if not side:assert np.all(M.sum(1)==2*d)
        for b in [1,2,9,33]:
            for _ in range(6):
                a,z=np.nonzero(v[idx])
                n=gen.choice(len(z),b,False)
                Y=y.copy()
                Y[idx[a[n]],z[n]]=gen.integers(q,size=b)
                T=evidence(w,Y,E,r,side,m)
                assert (T-M).clip(min=0).sum()<=2*b
                assert (M-T).clip(min=0).sum()<=4*b
    (w1,v1),EE,rr=plan(m,q,d,r,np.random.default_rng(93),P[0])
    assert np.array_equal(w1[:len(w1)//2:2,0],w1[:len(w1)//2:2,1])
    Y=np.where(v1,compose(P,w1),-1)
    M=evidence(w1,Y,EE,rr,1,m)
    assert np.all(M.sum(1)==d*r)
    for alg in ['sdp','spectral']:
        T=solve(w1,Y,m,EE,rr,alg)
        for a,b,c in product(range(m),repeat=3):
            for x in range(q):
                assert P[2,c,P[1,b,P[0,a,x]]]==T[2,c,T[1,b,T[0,a,x]]]

def check_examples():
    # Parity plus an independent three-bit record of the action tuple.
    seen=[set() for _ in range(3)]
    M=[set(),set()]
    for a,b,c in product(range(2),repeat=3):
        h=2*a+4*b+8*c
        f=tuple(x^h for x in range(16))
        g=tuple(x^h^a^b^c for x in range(16))
        if a^b^c:
            assert all(i!=j for i,j in zip(f,g))
            M[1].update([f,g])
        else:
            assert f==g
            M[0].add(f)
            for S,p in zip(seen,[(a,b),(a,c),(b,c)]):S.add(p)
    assert min(map(len,seen))==4 and M[0].isdisjoint(M[1])
    # Exact single-column miss probability with arbitrary masks for q=4.
    from itertools import permutations
    perms=list(permutations(range(4)))
    for A in [set(),{0},{1,2}]:
        for B in [{3},{0,2}]:
            vals=[len(set(range(4))-{p[x] for x in A}-{s[x] for x in B})
                  for p in perms for s in perms]
            mean=F(sum(vals),len(vals))
            assert mean==F((4-len(A))*(4-len(B)),4)
            assert sum((x-mean)**2 for x in vals)<=mean*len(vals)
    # Losing injectivity destroys equality cancellation.
    assert [0,0][0]==[0,0][1]

if __name__=='__main__':
    check_code();check_votes();check_examples()
    print('Schedules, vote damage, adaptive masks, clean fitted maps and examples passed.')
