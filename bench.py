"""Run from the package root. Intended for sequential, single-threaded use."""
from learn import *
import json,hashlib,sys
from pathlib import Path

M=12; Q=10
def tasks(seed,loss):
    rng=lambda i:np.random.default_rng(seed+10000*i)
    g=rng(1)
    P=np.array([g.permutation(Q) for _ in range(3*M)]).reshape(3,M,Q)
    if loss:
        for a in P.reshape(-1,Q):
            i,j=g.choice(Q,2,False);a[i]=a[j]
    ds={'paired':plan(M,Q,2,4,rng(2)),'thin':plan(M,Q,1,4,rng(3)),
        'random':(random_design(M,Q,384,5,rng(4)),None,None),
        'spread':(random_design(M,Q,480,4,rng(5)),None,None)}
    return P,ds

def tests(P,ds,seed):
    g=np.random.default_rng(seed+60000)
    allw=np.indices((M,M,M)).reshape(3,-1).T
    seen=set(tuple(z) for (w,v),_,_ in ds.values() for z in compose(P,w))
    out={}
    for name,t in [('a3',1),('a6',2),('a12',4),('bac',2)]:
        T=P if name!='bac' else P[[1,0,2]]
        maps=compose(T,allw)
        ids=[n for n,a in enumerate(maps) if tuple(a) not in seen]
        keep=[]; targets=[]
        for _ in range(20000):
            z=g.choice(ids,t)
            y=np.arange(Q)
            for i in z:y=maps[i,y]
            if tuple(y) not in seen:
                keep.append(allw[z]);targets.append(y)
            if len(keep)==128:break
        assert len(keep)==128
        out[name]=(np.array(keep),np.array(targets))
    out['reverse']=out['a6']
    for d,((w,v),_,_) in ds.items():
        train=set(map(tuple,w))
        u=np.array([a for a in allw if tuple(a) not in train])
        z=u[g.integers(len(u),size=(128,2))]
        out[d]=(z,np.take_along_axis(compose(P,z[:,1]),compose(P,z[:,0]),1))
    return out

def noisy(P,w,v,case,seed):
    y=np.where(v,compose(P,w),-1)
    g=np.random.default_rng(seed+80000)
    if case in ('swap1','swap5'):
        for i in g.choice(len(y),5,False)[:1 if case=='swap1' else 5]:
            a,b=g.choice(np.flatnonzero(v[i]),2,False)
            y[i,a],y[i,b]=y[i,b],y[i,a]
    if case=='replace':
        n,x=np.nonzero(v)
        s=g.choice(len(n),10,False)
        y[n[s],x[s]]=(y[n[s],x[s]]+g.integers(1,Q,10))%Q
    if case=='coherent':
        z=(w[:,2,None]==0)&v&(y<2)
        y[z]=1-y[z]
    return y

def pairs(ids,P):
    bad=count=0
    if ids is None:return [0,0]
    # For overwrites a last output need not have a unique preimage.
    if any(len(set(z))<Q for z in P.reshape(-1,Q)):return None
    for a,b in zip(ids,[P[0],P[2].argsort(1)]):
        i,j=np.nonzero(np.triu(a.ravel()[:,None]==a.ravel(),1))
        count+=len(i);bad+=int((b.ravel()[i]!=b.ravel()[j]).sum())
    return [bad,count]

def lookup(F,z):
    if F is None:return np.full((len(z),Q),-1)
    y=np.tile(np.arange(Q),(len(z),1))
    for block in z.transpose(1,0,2):
        y=np.where(y<0,-1,np.take_along_axis(table(F,block),y,1))
    return y

def score(test,design,model,mode):
    out={};bad=None
    for name in ('a6','a3','a12',design,'bac','reverse'):
        z,target=test[name]
        if name=='reverse':z=z[:,:,::-1]
        start=clock()
        if mode=='lookup':y=lookup(model,z)
        elif mode=='char':
            u=z+np.array([0,M,2*M]) if name not in ('bac','reverse') else (
                z+np.array([M,0,2*M]) if name=='bac' else z+np.array([2*M,M,0]))
            y=chars(model,u,Q)
        elif mode=='table':
            y=np.tile(np.arange(Q),(len(z),1))
            for h in range(z.shape[1]):
                for a in range(3):
                    y=model[a,z[:,h,a,None],y]
        else:y=chain(model,z,mode=='tanh')
        dt=clock()-start
        out['raw6' if name==design else name]=int((y==target).sum())
        if name=='a6':
            ok=y==target
            out['abstain']=int((y<0).sum())
            out['infer_ms']=round(dt*1000,4)
            if not ok.all():
                i,x=np.argwhere(~ok)[0]
                bad=[z[i].tolist(),int(x),int(target[i,x]),int(y[i,x])]
            out['failure']=bad
            out['mask']=np.packbits(ok).tobytes().hex()
    return out

def block(seed,d,case,quick=False):
    P,ds=tasks(seed,case=='loss')
    test=tests(P,ds,seed)
    (w,v),edges,r=ds[d]
    y=noisy(P,w,v,case,seed)
    truth=compose(P,w)
    base=dict(seed=seed,design=d,case=case,N=int(v.sum()),changes=int(((y!=truth)&v).sum()))
    def record(name,obj,kind,elapsed,ids=None,generated=0,tick=0,meta=None):
        if kind in ('char','table'):size=obj.nbytes
        else:size=0 if obj is None else sum(x.nbytes for x in obj)
        return dict(**base,name=name,sec=round(elapsed,6),bytes=size,steps=tick,extra=generated,
                    overrun=bool(tick and elapsed>2),pairs=pairs(ids,P),label_edits=meta,**score(test,d,obj,kind))
    rows=[]
    for fun in (['fold','leave','search','consensus'] if d=='paired' and not quick else ['fold']):
        start=clock()
        F=folded(w,y,M) if fun=='fold' else deletion(w,y,M,fun,np.random.default_rng(seed+90000))
        rows.append(record(fun,F,'lookup',clock()-start,None if F is None else F[:2]))
    if edges is not None:
        for alg in ['spectral','sdp']:
            start=clock()
            T=solve(w,y,M,edges,r,alg)
            duration=clock()-start
            ids=T[0],T[2].argsort(1)
            rows.append(record(alg,T,'table',duration,ids))
            start=clock()
            U=refine(w,y,T)
            duration+=clock()-start
            ids=U[0],U[2].argsort(1)
            rows.append(record(alg+'-refit',U,'table',duration,ids))
            if alg=='spectral':
                R=U
                prep=duration
                start=clock()
                W=compile_maps(R)
                rows.append(record('compiled',W,'matrix',prep+clock()-start,ids))
                assert all(rows[-1][k]==rows[-2][k] for k in ('mask','a3','a12','raw6','bac','reverse'))
    opt=['plain','local','closed']
    if edges is not None:opt+=['recovered','relabel','augment']
    if case in ('clean','swap5') and d=='paired':
        opt+=['tanh','tanh-recovered','chars','chars-relabel','chars-augment']
    for name in opt:
        start=clock()
        data=y;ids=None;extra=0;edit=None
        if name=='local':ids=folded(w,y,M,once=True)[:2]
        if name=='closed':ids=folded(w,y,M)[:2]
        if name.endswith(('recovered','relabel','augment')):
            start-=prep
            if name.endswith('recovered'):ids=R[0],R[2].argsort(1)
            else:
                fitted=compose(R,w)
                data=fitted if name.endswith('augment') else np.where(v,fitted,-1)
                extra=int((data>=0).sum())
                stamp=clock()
                edit=[int(((y!=truth)&(data==truth)&v).sum()),int(((y==truth)&(data!=truth)&v).sum())]
                start+=clock()-stamp
        if name.startswith('chars'):
            model,step=train_chars(w,data,seed,start)
            elapsed=clock()-start
            if model is None:raise RuntimeError(('char limit',step))
            rows.append(record(name,model,'char',elapsed,ids,extra,step,edit))
        else:
            kind='tanh' if name.startswith('tanh') else 'matrix'
            model,elapsed,fast,n,step=train(w,data,M,seed,ids,start,kind=='tanh')
            if model is None:raise RuntimeError(('matrix limit',step))
            row=record(name,model,kind,elapsed,ids,extra,120,edit)
            row['timed_steps']=n
            row['timed6']=score(test,d,fast,kind)['a6'] if fast is not None else None
            rows.append(row)
    def ok(row):return np.unpackbits(np.frombuffer(bytes.fromhex(row['mask']),np.uint8)).astype(bool)
    ref=ok(next(a for a in rows if a['name']=='plain'))
    for a in rows:
        b=ok(a)
        a['gain']=int((b&~ref).sum());a['harm']=int((~b&ref).sum())
        assert a['a6']==int(ref.sum())+a['gain']-a['harm']
    return rows

def main(path,dev=False):
    if '--last' in sys.argv: seeds=[18096]
    else: seeds=range(18091,18097)
    with open(path,'x',encoding='utf-8') as f:
        for seed in ([39] if dev else seeds):
            for d,cases in [('paired',['clean','swap1','swap5','replace','coherent','loss']),
                            ('thin',['swap5']),('random',['swap5']),('spread',['swap5'])]:
                for case in (['swap5'] if dev else cases):
                    st=clock()
                    rows=block(seed,d,case)
                    for a in rows:f.write(json.dumps(a,separators=(',',':'))+'\n')
                    f.flush()
                    print(seed,d,case,len(rows),round(clock()-st,3),flush=True)
if __name__=='__main__':main(sys.argv[1],'--dev' in sys.argv)
