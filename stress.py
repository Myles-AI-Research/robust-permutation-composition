"""Independent finite audit for the post-fit certificate.
Every binary world, modulo two internal relabelings. The fitter never sees
which world is intended. The fitted reference is the all-identity family.
"""
import sys
from cert import *
from itertools import product
from fractions import Fraction
def check_inputs():
    T,ds=tasks(18091,False)
    (w,v),e,r=ds['paired']
    y=noisy(T,w,v,'clean',18091)
    args=dict(T=T,w=w,v=v,edges=e,r=r,y=y,B=0)
    answer=certificate(**args)
    if answer[-1]!=0 or certificate(**(args|dict(B=np.int8(0))))!=answer:
        raise RuntimeError('Invalid clean certificate')
    def change(x,index,value):
        z=x.copy()
        z[index]=value
        return z
    invalid=[dict(B=-1),dict(B=int(v.sum())+1),dict(B=0.5),dict(B=False),
        dict(T=T*0),dict(T=T[1:]),dict(r=0),dict(r=4.0),
        dict(w=change(w,(0,1),-1)),dict(w=change(w,1,w[0])),
        dict(edges=change(e,(1,0,0),12)),dict(edges=e[:,::-1]),
        dict(v=v.astype(int)),dict(y=y.astype(float)),dict(y=change(y,0,10)),
        dict(y=change(y,0,-2)),dict(v=change(v,-1,~v[-1]),y=change(y,-1,np.where(v[-1],-1,0))),
        dict(v=change(v,0,~v[0]),y=change(y,0,np.where(v[0],-1,0)))]
    for bad in invalid:
        try:
            certificate(**(args|bad))
        except ValueError:
            continue
        raise RuntimeError('Expected rejection of invalid '+str(list(bad)))
    print('Rejected',len(invalid),'invalid inputs')
check_inputs()
if sys.argv[1:]==['inputs']:
    sys.exit(0)
if not __debug__:
    raise SystemExit('Run the full stress test without -O')
m=6;q=2
# A0=C0=identity fixes the two gauges. Each remaining action is one bit.
N=1<<(3*m-2)
actions=np.zeros((3,m,N),dtype='uint8')
for bit,(l,a) in enumerate([(l,a) for l in range(3) for a in range(m) if l==1 or a]):
    actions[l,a]=(np.arange(N)>>bit)&1
for seed in (7278,7279):
    (w,v),E,r=plan(m,q,1,4,np.random.default_rng(seed))
    order=set(map(tuple,w))
    untrained=[x for x in product(range(m),repeat=3) if x not in order]
    def evaluate(a,b,c):
        return actions[0,a]^actions[1,b]^actions[2,c]
    R=np.zeros(N,int)
    for z in untrained:R+=evaluate(*z)
    A=np.array([evaluate(*z) for z in w])
    ref=np.tile(np.arange(q),(3,m,1))
    x=v.argmax(1)
    for k in (0,1,2,3,4,5,8,10,16):
        bad=np.zeros(len(w),dtype='uint8')
        bad[:k]=1
        y=np.full((len(w),q),-1)
        y[np.arange(len(w)),x]=x^bad
        dist=(A!=bad[:,None]).sum(0)
        for budget in sorted(set([k,2*k,min(20,k+5)])):
            f,a,bound=certificate(ref,w,v,y,E,r,budget)
            value=Fraction(int(R[dist<=budget].max()),len(untrained))
            assert value<=bound
            print(seed,k,budget,int((dist<=budget).sum()),value,bound)
print('Complete binary check passed:',N,'worlds per design, 2 designs')
# Nonvacuous stress. Against a fixed fitted reference, check every
# single-action transposition as the true device, using the exact cost.
for seed in [18091,18095]:
    P,ds=tasks(seed,False)
    (w,v),E,r=ds['paired']
    y=noisy(P,w,v,'clean',seed)
    wseen=set(map(tuple,w))
    unused=np.array([z for z in product(range(12),repeat=3) if z not in wseen])
    base=compose(P,unused)
    bounds={};cover=0;tot=0
    for i in range(3):
        for a in range(12):
            for x in range(10):
                for z in range(x):
                    T=P.copy()
                    T[i,a,[x,z]]=T[i,a,[z,x]]
                    B=int(((compose(T,w)!=y)&v).sum())
                    if B not in bounds:bounds[B]=certificate(P,w,v,y,E,r,B)[-1]
                    risk=Fraction(int((compose(T,unused)!=base).sum()),base.size)
                    assert risk==Fraction(1,60) and risk<=bounds[B]
                    cover+=bounds[B]<1
                    tot+=1
    print(seed,'positive-error cases with bound below one',cover,'/',tot,'bounds',min(bounds.values()),max(bounds.values()))
