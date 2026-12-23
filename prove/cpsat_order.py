"""Second method, split into ordered cases (used for side 13).
All placements of cubes of side >= 2 are grouped into classes under the 48 symmetries of the cube, and the classes are listed in a
fixed order. In every cutting there is a first class in this order that occurs in it:
  case k = class k occurs (by symmetry, at its representative position) and none of the classes before it occurs.
  The last case = no class from the list occurs.
CP-SAT decides for each case whether at most K cubes are possible. If it finds no answer within the time limit, pick a cube t and split:
  +t: the cutting contains t (or an image of t under the remaining symmetries, which can then be moved to t);
  -t: the cutting contains neither t nor any of these images.
The remaining symmetries are those that fix every cube fixed so far. The set of excluded placements is invariant under them.
If all cases are impossible, at least K+1 cubes are needed. Only the pushing lemma and symmetry are used, not the weight certificates.
The order and the choice of t affect only the speed, not correctness. The order was taken from the first method; t is chosen by
linear programming (HiGHS).
Usage: python3 cpsat_order.py SIDE K SECONDS_PER_CALL PROCESSES ORDER_FILE LOG_FILE
An interrupted run can be continued with the same log file. At the end the log is checked recursively from the top."""
import sys,time,itertools,os
import numpy as np, highspy
from multiprocessing import Pool
from ortools.sat.python import cp_model
n,K,TL,W=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]); OF,F=sys.argv[5:7]
assert all(n%p for p in range(2,n)),'this version handles prime sides only'
ok=lambda s,v: s==n-1 or not(v==1 or n-s-v==1)
canon=lambda t:(t[0],)+tuple(sorted(min(v,n-t[0]-v) for v in t[1:]))
SYM=[(p,f) for p in itertools.permutations(range(3)) for f in itertools.product((0,1),repeat=3)]
act=lambda g,t:(t[0],)+tuple((n-t[0]-t[1+g[0][a]]) if g[1][a] else t[1+g[0][a]] for a in range(3))
ALL=[(s,)+p for s in range(2,n) for p in itertools.product([v for v in range(n-s+1) if ok(s,v)],repeat=3)]
CLASS={canon(t) for t in ALL}; ORDER=[tuple(map(int,l.split())) for l in open(OF)]
assert len(set(ORDER))==len(ORDER) and set(ORDER)<=CLASS; RANK={c:i for i,c in enumerate(ORDER)}
apart=lambda t,u:any(t[1+i]+t[0]<=u[1+i] or u[1+i]+u[0]<=t[1+i] for i in range(3))
def state(job):
    """For one case: the fixed cubes, the placements still allowed, the remaining symmetries"""
    k,D=job; fix=[ORDER[k]] if k<len(ORDER) else []; T=[t for t in ALL if RANK.get(canon(t),len(ORDER))>=k]
    G=[g for g in SYM if all(act(g,t)==t for t in fix)]; T=[t for t in T if t in fix or all(apart(t,f) for f in fix)]
    for sg,t in D:
        assert t in T and t not in fix
        if sg=='+': fix=fix+[t]; T=[u for u in T if u in fix or apart(u,t)]; G=[g for g in G if act(g,t)==t]
        else: O={act(g,t) for g in G}; T=[u for u in T if u not in O]
    return fix,T,G
def rows(T):
    cov={}
    for i,(s,a,b,c) in enumerate(T):
        for x in range(a,a+s):
            for y in range(b,b+s):
                for z in range(c,c+s): cov.setdefault((x,y,z),[]).append(i)
    keep=[]
    for f in sorted({frozenset(L) for L in cov.values()},key=len,reverse=True):      # drop constraints implied by others
        if not any(f<=g for g in keep): keep.append(f)
    return [sorted(L) for L in keep]
def relax(T,R,fix):
    """Linear relaxation (floating point, used only to choose t)"""
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); h.setOptionValue('solver','ipm'); h.setOptionValue('run_crossover','off')
    L=highspy.HighsLp(); L.num_col_=len(T); L.num_row_=len(R); L.col_cost_=np.array([-(t[0]**3-1.) for t in T]); L.col_lower_=np.array([1. if t in fix else 0. for t in T]); L.col_upper_=np.full(len(T),1e30)
    L.row_lower_=np.full(len(R),-1e30); L.row_upper_=np.ones(len(R)); L.a_matrix_.format_=highspy.MatrixFormat.kRowwise
    L.a_matrix_.start_=np.cumsum([0]+[len(r) for r in R]); L.a_matrix_.index_=np.concatenate([np.array(r) for r in R]); L.a_matrix_.value_=np.ones(sum(len(r) for r in R))
    h.passModel(L); h.run(); return h
def lower(h): return n**3+h.getInfo().objective_function_value
def pick(job):
    """Pick a cube t that raises the linear bound a lot on both sides"""
    fix,T,G=state(job); R=rows(T); h=relax(T,R,fix); v=lower(h); x=h.getSolution().col_value; ix={t:i for i,t in enumerate(T)}
    orb={}
    for t in T:
        if t not in fix: orb.setdefault(min(act(g,t) for g in G),set()).add(t)
    C=sorted(((sum(x[ix[u]] for u in O)*(t[0]**3-1),t) for t,O in orb.items()),reverse=True)[:10]; best=None
    for _,t in C:
        i=ix[t]; h.changeColBounds(i,1.,1e30); h.run(); a=min(lower(h),K+1.) if h.getModelStatus()==highspy.HighsModelStatus.kOptimal else K+1.; h.changeColBounds(i,0.,1e30)
        for u in orb[t]: h.changeColBounds(ix[u],0.,0.)
        h.run(); b=min(lower(h),K+1.)
        for u in orb[t]: h.changeColBounds(ix[u],0.,1e30)
        q=(min(a-v,12)+min(b-v,12)+(4 if b>=K+1 else 0),t)
        if best is None or q>best: best=q
    return best[1]
def key(j): return str(j[0])+''.join(sg+','.join(map(str,t)) for sg,t in j[1])
def run(job):
    t0=time.time(); fix,T,G=state(job); R=rows(T)
    if lower(relax(T,R,fix))>K-12:            # too far from the target: split at once
        m=cp_model.CpModel(); x=[m.NewBoolVar('') for _ in T]
        for t,v in zip(T,x):
            if t in fix: m.Add(v==1)
        for L in R: m.AddAtMostOne([x[i] for i in L])
        m.Add(sum((t[0]**3-1)*v for t,v in zip(T,x))>=n**3-K)          # a cube of side s saves s^3-1; at most K cubes means saving at least n^3-K
        S=cp_model.CpSolver(); p=S.parameters; p.num_workers=1; p.max_time_in_seconds=TL; p.linearization_level=2
        p.add_lp_constraints_lazily=False; p.symmetry_level=0; p.cp_model_probing_level=0; p.root_lp_iterations=1000000     # affects speed only
        r=S.StatusName(S.Solve(m))
        if r=='INFEASIBLE': return job,'impossible',time.time()-t0,None
        if r in('OPTIMAL','FEASIBLE'): return job,'possible',time.time()-t0,None
    return job,'split',time.time()-t0,pick(job)
if __name__=='__main__':
    old={}; num=lambda t:','.join(map(str,t))
    if os.path.exists(F):
        for l in open(F): a=l.rstrip('\n').split('\t'); old[a[0]]=(a[1],tuple(map(int,a[3].split(','))) if len(a)>3 else None)
    ROOT=[(k,()) for k in range(len(ORDER)+1)]
    kids=lambda j:[(j[0],j[1]+((sg,old[key(j)][1]),)) for sg in '+-']
    def pending(j):
        r=old.get(key(j))
        return [j] if r is None else [x for c in kids(j) for x in pending(c)] if r[0]=='split' else []
    with Pool(W) as P, open(F,'a') as f:
        busy=[P.apply_async(run,(j,)) for r in ROOT for j in pending(r)]
        while busy:
            rest=[]; got=False
            for q in busy:
                if not q.ready(): rest.append(q); continue
                j,r,t,b=q.get(); got=True; old[key(j)]=(r,b); print(key(j),r,f'{t:.1f} s',*([num(b)] if b else []),sep='\t',file=f,flush=True)
                if r=='split': rest+=[P.apply_async(run,(c,)) for c in kids(j)]
            busy=rest
            if not got: time.sleep(.2)
    cnt=[0,0,0]
    def proved(j,d=0):
        r=old.get(key(j),('missing',))[0]; cnt[2]=max(cnt[2],d)
        if r=='impossible': cnt[0]+=1; return True
        if r=='split': cnt[1]+=1; return all([proved(c,d+1) for c in kids(j)])
        return False
    bad=[key(j) for j in ROOT if not proved(j)]
    print(f'side {n}, at most {K} cubes: {len(ROOT)} cases; {cnt[0]} excluded by the solver, {cnt[1]} splits, depth {cnt[2]};',f'all impossible, so at least {K+1} cubes' if not bad else f'not all excluded: {bad[:6]}')
