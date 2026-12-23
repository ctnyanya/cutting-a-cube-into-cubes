# Finds the integer weight certificates (see PROOF.md, section 6). Unit cubes alone need n^3 cubes; a cube of side s saves s^3-1.
# Give every cell an integer weight z (denominator D) so that every admissible cube of side s covers weight >= D(s^3-1).
# Then at most (sum of z)/D cubes can be saved. The certificates are checked separately by verify/check_cert.cpp and in Lean.
import sys,time,itertools,json,numpy as np, highspy
from multiprocessing import Pool
def setup(n_,UB_):
    global n,UB,N,ps,T,tid,cells,G,H,cur,rows,sv,Kc,lim,U,rmax,cover,act
    n,UB=n_,UB_; N=n**3; ps=[p for p in range(2,n) if n%p==0 and all(p%q for q in range(2,p))]
    ok=lambda s,v: s==n-1 or not(v==1 or n-s-v==1)
    T=[(s,)+p for s in range(2,n) for p in itertools.product([v for v in range(n-s+1) if ok(s,v)],repeat=3)]
    U=len(T); T+=[(1,)+p for p in itertools.product(range(n),repeat=3)]
    tid={t:i for i,t in enumerate(T)}
    cells=[frozenset(((x+i)*n+y+j)*n+z+k for i in range(s) for j in range(s) for k in range(s)) for s,x,y,z in T]
    G=np.array([[tid[(t[0],)+tuple((n-t[0]-t[1+p[a]]) if f[a] else t[1+p[a]] for a in range(3))] for t in T] for p in itertools.permutations(range(3)) for f in itertools.product((0,1),repeat=3)])
    cover=[[] for _ in range(N)]
    for i in range(U):
        for q in cells[i]: cover[q].append(i)
    rep={}
    for q in range(N):
        if cover[q]: rep.setdefault(frozenset(cover[q]),q)
    byel={}; rmax=set()
    for v in sorted(rep,key=len,reverse=True):
        a=min(v,key=lambda i:len(byel.get(i,())))
        if any(v<=k for k in byel.get(a,())): continue
        rmax.add(rep[v])
        for i in v: byel.setdefault(i,[]).append(v)
    rows=list(range(N)); ridx={q:q for q in rows}
    sv=np.array([t[0]**3-1 for t in T]); lim=N-UB+1   # to show: savings < lim
    Kc=np.array([[t[0]**3-(1 if t[0]%p else 0) for t in T] for p in ps]).reshape(len(ps),len(T))
    H=highspy.Highs(); H.setOptionValue('output_flag',False); H.setOptionValue('threads',1)
    lp=highspy.HighsLp(); lp.num_col_=U+N+len(ps); lp.num_row_=len(rows)+len(ps)
    lp.col_cost_=np.concatenate([-sv[:U].astype(float),np.zeros(N),np.full(len(ps),1000.)]); lp.col_lower_=np.zeros(U+N+len(ps)); lp.col_upper_=np.ones(U+N+len(ps))*1e30
    lp.row_lower_=np.array([1. if q in rmax else -1e30 for q in rows]+[-1e30]*len(ps)); lp.row_upper_=np.array([1. if q in rmax else 1e30 for q in rows]+[N-8.]*len(ps))
    st=[0];ix=[];va=[]
    for i,c in enumerate(cells[:U]):
        r=sorted(ridx[q] for q in c if q in ridx); ix+=r; va+=[1.]*len(r)
        for k in range(len(ps)): ix.append(len(rows)+k); va.append(float(Kc[k][i]))
        st.append(len(ix))
    for j in range(N+len(ps)): ix.append(j); va.append(1. if j<N else -1.); st.append(len(ix))
    lp.a_matrix_.format_=highspy.MatrixFormat.kColwise; lp.a_matrix_.start_=np.array(st); lp.a_matrix_.index_=np.array(ix); lp.a_matrix_.value_=np.array(va)
    H.passModel(lp); cur=set()
MM=2000.
def setx(i,on):
    if i<U: H.changeColBounds(i,0,0 if on else 1e30)
    else:
        q=i-U; H.changeColCost(i,MM if on else 0.)
        if on or q in rmax: H.changeRowBounds(q,1,1)
        else: H.changeRowBounds(q,-1e30,1e30)
def solve(E,fix):
    global cur
    fb=[i for i in fix if i<U]; E2=set(E)
    for i in fix:
        if i>=U: E2|=set(cover[i-U]); E2.discard(i)
    dead=[i for i in E2 if i>=U and not cover[i-U]]
    for i in cur-E2: setx(i,False)
    for i in E2-cur: setx(i,True)
    cur=E2
    for i in fb: H.changeColBounds(i,1,1)
    H.run(); assert H.getModelStatus()==highspy.HighsModelStatus.kOptimal,H.getModelStatus()
    v=-H.getInfo().objective_function_value; sol=H.getSolution(); x=np.array(sol.col_value)[:U+N]; y=np.array(sol.row_dual)
    for i in fb: H.changeColBounds(i,0,1e30)
    return v,x,y
DS=[1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,24,30,36,42,48,60,84,120,180,360,840,2520,10**4,10**5,10**6]
def cert(E,fix,y,ray=False):
    """Turn a dual solution into an integer certificate; return None if it does not verify"""
    occ=set().union(*[cells[i] for i in fix]) if fix else set()
    al=[i for i in range(len(T)) if i not in E and not(cells[i]&occ)]
    free=np.array([1 if (U+q) in E else 0 for q in range(N)]+[0]*len(ps))
    zs=[-y]
    base=sum(int(sv[i]) for i in fix); kb=[N-8-sum(int(Kc[k][i]) for i in fix) for k in range(len(ps))]
    for z in zs:
     if isinstance(z,tuple): z=z[0]*y+0
     z=np.where(free>0,z,np.maximum(0,z))
     for D in DS:
        for f in (lambda a:np.floor(a+.5),lambda a:np.ceil(a-1e-6)):
            Z=f(z*D).astype(np.int64); W=np.zeros(N,np.int64); W[rows]=Z[:len(rows)]; mu=Z[len(rows):]
            for c in occ: W[c]=0
            tot=D*base+int(W.sum())+sum(int(m)*k for m,k in zip(mu,kb))
            if tot>=D*lim: continue
            A=W.reshape(n,n,n); P=np.zeros((n+1,)*3,np.int64); P[1:,1:,1:]=A.cumsum(0).cumsum(1).cumsum(2)
            good=True
            for i in al:
                s,a,b,c=T[i]; q=P[a+s,b+s,c+s]-P[a,b+s,c+s]-P[a+s,b,c+s]-P[a+s,b+s,c]+P[a,b,c+s]+P[a,b+s,c]+P[a+s,b,c]-P[a,b,c]
                if q+sum(int(m)*int(Kc[k][i]) for k,m in enumerate(mu))<D*int(sv[i]): good=False; break
            if good: return {'F':[list(T[i]) for i in fix],'D':D,'mu':[int(m) for m in mu],'w':{int(c):int(W[c]) for c in np.nonzero(W)[0]}}
    return None
def leaf(a):
    E,fix=a; v,x,y=solve(E,fix)
    if v<lim-1e-6:
        c=cert(E,fix,y,v<-1e8)
        if c: return v,None,c
    return v,x,None
def orbits(stab,I):
    seen=set(); r=[]
    for i in I:
        if i not in seen: o=frozenset(int(a) for a in stab[:,i]); seen|=o; r.append(o)
    return r
if __name__=='__main__':
    n0,U0,T0,W=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]); t0=time.time(); setup(n0,U0); K=int(sys.argv[5]) if len(sys.argv)>5 else 12; UN=len(sys.argv)>6
    out=[]; st={'lp':0,'node':0,'maxd':0}
    P=Pool(W,setup,(n0,U0)) if W>1 else None
    def many(js):
        st['lp']+=len(js); return P.map(leaf,js,chunksize=max(1,len(js)//(4*W))) if P else [leaf(j) for j in js]
    print('side',n,'target',UB,'large cubes',U,'relevant cells',len(rmax),'setup',round(time.time()-t0,1),flush=True)
    def prove(fix,E,d):
        st['node']+=1; st['maxd']=max(d,st['maxd']); E=set(E); F=set(fix); occ=set().union(*[cells[i] for i in fix]) if fix else set()
        stab=np.array([g for g in G if {int(g[i]) for i in fix}==F]) if fix else G
        al=orbits(stab,[i for i in range(len(T) if UN else U) if i not in E and i not in F and not(cells[i]&occ)]); full=(d==0)
        while True:
            if time.time()-t0>T0: raise TimeoutError
            v,x,c=leaf((frozenset(E),tuple(fix))); st['lp']+=1
            if c: out.append(c); return
            if d<=1: print('  '*d,'level',d,[T[i] for i in fix],'bound %.3f'%(N-v),'orbits left',len(al),'lemmas',len(out),st,round(time.time()-t0,1),flush=True)
            sc=sorted(((sum(x[i] for i in o)*sv[min(o)],k) for k,o in enumerate(al)),reverse=True)
            cand=list(range(len(al))) if full else ([k for a,k in sc if a>1e-7][:K] or [k for a,k in sc][:K])
            R=many([(frozenset(E),tuple(fix)+(min(al[k]),)) for k in cand]); drop=[]
            for k,(w,_,c) in zip(cand,R):
                if c: out.append(c); drop.append(k)
            if drop:
                for k in drop: E|=al[k]
                al=[o for k,o in enumerate(al) if k not in drop]; continue
            full=False
            pos=[k for a,k in sc if a>1e-7][:K] or [k for a,k in sc][:K]; val={k:R[cand.index(k)][0] for k in pos if k in cand}
            Q=many([(frozenset(E|al[k]),tuple(fix)) for k in val]); best=max(((min(v-val[k],10)+min(v-q[0],10)+(4 if q[2] else 0),k) for k,q in zip(val,Q)))
            o=al.pop(best[1]); prove(tuple(fix)+(min(o),),E,d+1); E|=o
            if d<=1: json.dump({'n':n,'UB':UB,'steps':out,'partial':True},open('part%d.json'%n,'w'))
    try: prove((),set(),0); done=True
    except TimeoutError: done=False
    print('side',n,'done' if done else 'timeout','lemmas',len(out),st,round(time.time()-t0,1),flush=True)
    if done: json.dump({'n':n,'UB':UB,'steps':out},open('cert%d.json'%n,'w'))
    if P: P.terminate()
