"""One model invocation per chain, with raw interface scores passed forward."""
from design import *
from time import perf_counter as clock

def compile_maps(P):
    return np.eye(P.shape[-1])[P]

def chain(T,w,nonlinear=False):
    n,t=w.shape[:2]
    z=np.broadcast_to(np.eye(T[0].shape[1]),(n,T[0].shape[1],T[0].shape[1]))
    for l in range(t):
        for j,H in enumerate(T):
            z=z@H[w[:,l,j]]
            if nonlinear and j<2:z=np.tanh(z)
    return z.argmax(2)

def adam(model,grad,V,U,step,lr):
    for W,g,a,b in zip(model,grad,V,U):
        a*=.9; a+=.1*g
        b*=.99; b+=.01*g*g
        W-=lr*np.sqrt(1-.99**step)/(1-.9**step)*a/(np.sqrt(b)+1e-8)

def projection(ids):
    z=ids.flatten()
    A=(z[:,None]==z).astype(float)
    return np.eye(len(z))-A/A.sum(1,keepdims=True)

def train(w,y,m,seed,ids,start,nonlinear=False):
    rng=np.random.default_rng(seed+700)
    q=y.shape[1]; h=2*q
    model=[rng.standard_normal((m,i,j))/np.sqrt(i) for i,j in [(q,h),(h,h),(h,q)]]
    V=[np.zeros_like(a) for a in model];U=[a.copy() for a in V]
    X=[np.eye(m)[a].T.copy() for a in w.T]
    target=np.eye(q)[y]
    if ids is not None:L,R=map(projection,ids)
    main=timed=None; elapsed=None; tick=0
    for step in range(1,241):
        A,B,C=[H[i] for H,i in zip(model,w.T)]
        if nonlinear:A=np.tanh(A)
        F=A@B
        if nonlinear:F=np.tanh(F)
        e=(F@C-target)*(y>=0)[:,:,None]
        g=e@C.transpose(0,2,1)
        if nonlinear:g*=1-F**2
        a=g@B.transpose(0,2,1)
        if nonlinear:a*=1-A**2
        grad=[(u@v.reshape(len(w),-1)).reshape(H.shape)
              for u,v,H in zip(X,[a,A.transpose(0,2,1)@g,F.transpose(0,2,1)@e],model)]
        if ids is not None:
            grad[0]+=(L@model[0].reshape(-1,h)).reshape(m,q,h)
            grad[2]+=(R@model[2].transpose(0,2,1).reshape(-1,h)).reshape(m,q,h).transpose(0,2,1)
        adam(model,grad,V,U,step,.045)
        now=clock()-start
        if now<=.2:
            timed=[a.copy() for a in model]; tick=step
        # Keep a fixed-work diagnostic even after a timeout.
        if step==120:
            main=[a.copy() for a in model];elapsed=now
            if now>.2:break
        if now>.2 and step>=120:break
    return main,elapsed,timed,tick,step

def encode(w,m):
    # Prefix-free. First six codewords are single letters. The rest
    # use five possible leading letters and six possible final letters.
    out=[]
    for sentence in w:
        z=[]
        for x in sentence.ravel():
            z.extend([x] if x<6 else [6+(x-6)//6,(x-6)%6])
        out.append(z)
    return np.array([a+[-1]*(max(map(len,out))-len(a)) for a in out])

def chars(W,w,q):
    batch=len(w)
    z=np.broadcast_to(np.eye(q,W.shape[1]),(batch,q,W.shape[1]))
    for code in encode(w,12).T:
        z=np.where((code>=0)[:,None,None],np.tanh(z@W[code]),z)
    return z[:,:,:q].argmax(2)

def train_chars(w,y,seed,start):
    rng=np.random.default_rng(seed+901)
    q=y.shape[1];h=2*q
    W=rng.standard_normal((11,h,h))/np.sqrt(h)
    V=np.zeros_like(W);U=V.copy()
    text=encode(w+np.array([0,12,24]),12)
    ns,xs=np.nonzero(y>=0)
    for step in range(1,321):
        select=rng.integers(len(ns),size=64)
        n,x=ns[select],xs[select]
        hist=[np.eye(q,h)[x,None,:]]
        codes=text[n].T
        for a in codes:
            hist.append(np.where((a>=0)[:,None,None],np.tanh(hist[-1]@W[a]),hist[-1]))
        g=np.zeros_like(hist[-1])
        g[:,0,:q]=hist[-1][:,0,:q]-np.eye(q)[y[n,x]]
        grad=np.zeros_like(W)
        for a,z,v in zip(codes[::-1],hist[-2::-1],hist[:0:-1]):
            D=g*(1-v*v)*(a>=0)[:,None,None]
            batch=z.transpose(0,2,1)@D
            grad+=(np.eye(11)[a].T@batch.reshape(len(a),-1)).reshape(W.shape)
            g=np.where((a>=0)[:,None,None],D@W[a].transpose(0,2,1),g)
        adam([W],[grad],[V],[U],step,.015)
        # Flag any timeout in the driver.
    return W,step
