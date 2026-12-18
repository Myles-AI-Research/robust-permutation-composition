from bench import *
from statistics import mean,median

def generate(seed):
    q=12 if seed>=19301 else 10
    g=lambda a:np.random.default_rng(seed+10000*a)
    rng=g(1)
    P=np.array([rng.permutation(q) for _ in range(36)]).reshape(3,12,q)
    ds={'random':random_design(12,q,84 if q==12 else 192,q//2,g(4))}
    if q==10:
        ds['thin'],edges,r=plan(M,q,1,4,g(2))
    seen={tuple(z) for w,_ in ds.values() for z in compose(P,w)}
    allw=np.indices((12,12,12)).reshape(3,-1).T
    u=np.array([row for row,y in zip(allw,compose(P,allw)) if tuple(y) not in seen])
    rng=g(6)
    tests=[];targets=[]
    for _ in range(30000):
        z=u[rng.integers(len(u),size=2)]
        a,b=compose(P,z)
        if tuple(b[a]) not in seen:
            tests.append(z);targets.append(b[a])
        if len(tests)==128:break
    assert len(tests)==128
    tests=np.array(tests)
    target=np.array(targets)
    for d,(w,v) in ds.items():
        for c in (['clean','swap1','swap5'] if q==12 else ['swap5']):
            y=noisy(P,w,v,c,seed)
            def rec(name,t,pred,k=0,timed=None,chosen=''):
                ok=pred==target
                i,x=(0,0) if ok.all() else np.argwhere(~ok)[0]
                return dict(seed=seed,design=d,case=c,name=name,N=int(v.sum()),
                   hits=int(ok.sum()),mask=np.packbits(ok).tobytes().hex(),sec=round(t,6),
                   abstain=int((pred<0).sum()),tick=k,selected=chosen,
                   fail=None if ok.all() else [tests[i].tolist(),int(x),int(target[i,x]),int(pred[i,x])],
                   timed=None if timed is None else int((timed==target).sum()))
            names=['plain','local','closed']
            if d=='thin':
                start=clock()
                X=refine(w,y,solve(w,y,M,edges,r,'spectral'))
                prep=clock()-start
                Z=refine(w,y,solve(w,y,M,edges,r,'sdp'))
                pick=max([X,Z],key=lambda T:int((compose(T,w)==y).sum()))
                W=compile_maps(pick); t=clock()-start
                yield rec('select',t,chain(W,tests),chosen='spectral' if pick is X else 'sdp')
                names+=['recovered']
                start=clock()
                half=len(w)//2
                Y=y.copy();Y[half:]=-1
                A=align(evidence(w,Y,edges,r,0,M),M,q,'sdp').argsort(1)
                (ww,vv),ee,rr=plan(M,q,1,4,g(2),A)
                assert (ww==w).all() and (vv[:half]==v[:half]).all()
                yy=noisy(P,w,vv,c,seed)
                assert (yy[:half]==Y[:half]).all()
                T=solve(w,yy,M,ee,rr,'sdp')
                assert (T[0]==A).all()
                W=compile_maps(T)
                yield rec('adaptive',clock()-start,chain(W,tests))
            if q==12:
                for name in ['fold','leave','search','consensus']:
                    start=clock()
                    F=folded(w,y,M) if name=='fold' else deletion(w,y,M,name,g(9))
                    t=clock()-start
                    pred=np.full_like(target,-1)
                    if F is not None:
                        a,b=[table(F,tests[:,h]) for h in range(2)]
                        pred=np.where(a<0,-1,np.take_along_axis(b,a,1))
                    yield rec(name,t,pred)
            for name in names:
                start=clock();ids=None
                if name=='recovered':
                    start-=prep
                    ids=X[0],X[2].argsort(1)
                if name in ('local','closed'):ids=folded(w,y,M,once=name=='local')[:2]
                model,t,fast,k,_=train(w,y,M,seed,ids,start)
                yield rec(name,t,chain(model,tests),k,None if fast is None else chain(fast,tests))

def read(path):
    groups=defaultdict(list)
    rows={}
    for row in Path(path).read_text().splitlines():
        a=json.loads(row)
        key=(a['N'],a['design'],a['case'],a['name'])
        groups[key].append(a)
        rows[key+(a['seed'],)]=a
    assert len(rows)==156,len(rows)
    for k,g in groups.items():
        N=128*(10 if k[0]==960 else 12)
        v=[100*x['hits']/N for x in g]
        time=[100*(x['timed'] if x['timed'] is not None else x['hits'])/N
            for x in g if x['timed'] is not None or x['sec']<=.2]
        print(*k,round(mean(v),3),round(min(v),3),round(median(a['sec'] for a in g)*1000,1),
             'timed',len(time),round(mean(time),2) if time else None,
             'hits',[x['hits'] for x in g])
    return rows
if __name__=='__main__':
    if len(sys.argv)==1:read(Path(__file__).with_name('follow.jsonl'))
    elif sys.argv[1]=='compare':
        a=read(Path(__file__).with_name('follow.jsonl'));b=read(sys.argv[2])
        diff=[(k,h) for k in a for h in a[k] if h not in ['timed','sec','tick'] and a[k][h]!=b[k][h]]
        if diff:raise SystemExit(str(diff[:10]))
        print('Follow-up fixed fields match.')
    else:
        with open(sys.argv[1],'x') as f:
            for seed in [*range(19201,19209),*range(19301,19305)]:
                for row in generate(seed): print(json.dumps(row,separators=(',',':')),file=f)
                f.flush()
                print(seed,flush=True)
