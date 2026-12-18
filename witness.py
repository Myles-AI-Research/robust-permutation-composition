"""Post hoc test of randomized conflict tracing on the 504-label panel."""
from follow import *
def greedy(w,y,seed):
    keep=np.ones(len(w),bool)
    rng=np.random.default_rng(seed+400010)
    q=y.shape[1]
    removed=[]
    for h in range(8):
        z=folded(w,y,M,keep,True)
        if not isinstance(z,int):return z,removed
        if h==7:break
        score=np.zeros(len(w))
        for _ in range(56):
            order=rng.permutation(len(w))
            proof=folded(w[order],y[order],M,keep[order],True)
            if isinstance(proof,int):
                ids=[a for a in range(len(w)) if proof>>a&1]
                score[order[ids]]+=1/len(ids)**2
        k=int(np.argmax(np.where(keep,score,-1)))
        keep[k]=False;removed.append(k)
    return None,removed
def audit(seed,c):
    g=lambda a:np.random.default_rng(seed+10000*a)
    rng=g(1)
    P=np.array([rng.permutation(12) for _ in range(36)]).reshape(3,12,12)
    w,v=random_design(12,12,84,6,g(4))
    y=noisy(P,w,v,c,seed)
    start=clock()
    F,removed=greedy(w,y,seed)
    elapsed=clock()-start
    bad=np.flatnonzero(((compose(P,w)!=y)&v).any(1))
    seen={tuple(z) for z in compose(P,w)}
    u=np.array([a for a in product(range(12),repeat=3)
                if tuple(compose(P,np.array([a]))[0]) not in seen])
    rng=g(6)
    hits=total=abstain=0
    example=None
    while total<1536:
        z=u[rng.integers(len(u),size=2)]
        a,b=compose(P,z)
        if tuple(b[a]) in seen:continue
        total+=12
        guess=np.full(12,-1)
        if F is not None:
            f,h=table(F,z)
            guess=np.where(f<0,-1,h[f])
        hits+=int((guess==b[a]).sum())
        abstain+=int((guess<0).sum())
        if example is None and (guess!=b[a]).any():
            x=int(np.flatnonzero(guess!=b[a])[0])
            example=[z.tolist(),x,int(b[a[x]]),int(guess[x])]
    return dict(seed=seed,case=c,removed=removed,bad=bad.tolist(),hits=hits,
        total=total,abstain=abstain,sec=round(elapsed,5),failure=example)
if __name__=='__main__':
    if len(sys.argv)==2:
        with open(sys.argv[1],'x') as f:
            for seed in range(19301,19305):
                for case in ['swap1','swap5']:
                    print(json.dumps(audit(seed,case)),file=f,flush=True)
    else:
        for a in map(json.loads,Path(__file__).with_name('witness.jsonl').read_text().splitlines()):
            b=audit(a['seed'],a['case'])
            assert all(b[k]==a[k] for k in a if k!='sec')
        print('Witness replay matched except timing.')
