"""Second method, split by the largest cube (used for side 12). First split by the size and position of the largest cube; CP-SAT decides
for each case whether at most K cubes are possible. If there is no answer within the time limit, split further by the size of the cube
that covers the next corner of the big cube (every corner is covered by some cube, and that cube sits exactly in the corner).
If all cases are impossible, at least K+1 cubes are needed. Only the pushing lemma, the eight-cube lemma (PROOF.md, sections 2 and 6)
and symmetry are used, not the weight certificates.
Usage: python3 cpsat_split.py SIDE K SECONDS_PER_CALL PROCESSES LOG_FILE [only these sizes, comma separated]
The log has one line per case, and an interrupted run can be continued. At the end the log is checked recursively from the top:
every case must be excluded, or all of its subcases must be."""
import sys,time,itertools,os
from multiprocessing import Pool
from ortools.sat.python import cp_model
n,K,TL,W,F=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),sys.argv[5]
only={int(t) for t in sys.argv[6].split(',')} if len(sys.argv)>6 else None
ok=lambda s,v: s==n-1 or not(v==1 or n-s-v==1)
CORNER=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1),(0,0,0)]
apart=lambda t,u:any(t[1+i]+t[0]<=u[1+i] or u[1+i]+u[0]<=t[1+i] for i in range(3))
at=lambda q,e:(e,)+tuple((n-e)*b for b in CORNER[q])          # the cube of side e in corner q
def reps(s):
    """One representative for each class of positions of a cube of side s under the 48 symmetries"""
    P=[v for v in range(n-s+1) if ok(s,v)]
    return sorted({tuple(sorted(min(v,n-s-v) for v in p)) for p in itertools.product(P,repeat=3)})
def children(job):
    """Split by the size of the cube in the next corner. The first three corners belong to the three axes: if the largest cube has the
    same coordinate on two axes, these axes can be swapped, so we may assume that the earlier corner cube is not smaller"""
    m0,pos,cs=job; q=len(cs)
    if q>=len(CORNER) or (CORNER[q]==(0,0,0) and pos==(0,0,0)): return None
    hi=m0
    if q in(1,2) and pos[q-1]==pos[q]: hi=min(hi,cs[q-1])
    B=[(m0,)+pos]+[at(i,e) for i,e in enumerate(cs)]
    return [(m0,pos,cs+(e,)) for e in range(hi,0,-1) if all(apart(at(q,e),b) or at(q,e)==b for b in B)]
key=lambda j:' '.join(map(str,(j[0],)+j[1]))+('|'+','.join(map(str,j[2])) if j[2] else '')
def run(job):
    m0,pos,cs=job; t0=time.time(); M=(m0,)+pos
    T=[M]+[t for s in range(2,m0+1) for p in itertools.product([v for v in range(n-s+1) if ok(s,v)],repeat=3) for t in [(s,)+p] if apart(t,M)]
    m=cp_model.CpModel(); x=[m.NewBoolVar('') for _ in T]; m.Add(x[0]==1); cov={}
    for v,(s,a,b,c) in zip(x,T):
        for i in range(s):
            for j in range(s):
                for k in range(s): cov.setdefault((a+i,b+j,c+k),[]).append(v)
    for L in cov.values(): m.AddAtMostOne(L)
    for q,e in enumerate(cs):
        if e==1:
            for v in cov.get(at(q,1)[1:],[]): m.Add(v==0)
        else: m.Add(x[T.index(at(q,e))]==1)
    ones=n**3-sum(t[0]**3*v for t,v in zip(T,x)); m.Add(ones>=0); m.Add(ones+sum(x)<=K)
    for p in [p for p in range(2,n) if n%p==0 and all(p%q for q in range(2,p))]:
        m.Add(ones+sum(v for t,v in zip(T,x) if t[0]%p)>=8)
    S=cp_model.CpSolver(); S.parameters.num_workers=1; S.parameters.max_time_in_seconds=TL; r=S.StatusName(S.Solve(m))
    return job,{'INFEASIBLE':'impossible','OPTIMAL':'possible','FEASIBLE':'possible'}.get(r,'timeout'),time.time()-t0
if __name__=='__main__':
    old={}
    if os.path.exists(F):
        for l in open(F): k,r=l.rstrip('\n').split('\t')[:2]; old[k]=r
    ROOT=[(s,p,()) for s in range(n-1,0,-1) for p in reps(s)]
    small=lambda j:K*j[0]**3<n**3                            # K cubes of this size have too little volume
    def split(j): return old.get(key(j))=='timeout' or any(k.startswith(key(j)+('|' if not j[2] else ',')) for k in old)
    def pending(j):
        if small(j) or old.get(key(j)) in('impossible','possible'): return []
        if split(j) and children(j) is not None: return [x for c in children(j) for x in pending(c)]
        return [j]
    with Pool(W) as P, open(F,'a') as f:
        while True:
            todo=[x for j in ROOT if only is None or j[0] in only for x in pending(j)]; tried={key(j) for j in todo if old.get(key(j))=='timeout'}
            todo=[j for j in todo if key(j) not in tried]     # do not repeat cases that cannot be split further
            if not todo: break
            for j,r,t in P.imap_unordered(run,todo): old[key(j)]=r; print(key(j),r,f'{t:.1f} s',sep='\t',file=f,flush=True)
    cnt=[0,0,0]
    def proved(j):
        if small(j): cnt[0]+=1; return True
        if old.get(key(j))=='impossible': cnt[1]+=1; return True
        if old.get(key(j))=='possible': return False
        c=children(j)
        if split(j) and c is not None: cnt[2]+=1; return all([proved(x) for x in c])
        return False
    bad=[key(j) for j in ROOT if not proved(j)]
    print(f'side {n}, at most {K} cubes: {len(ROOT)} sizes and positions of the largest cube; {cnt[0]} excluded by volume, {cnt[1]} excluded by the solver, {cnt[2]} splits;',f'all impossible, so at least {K+1} cubes' if not bad else f'not all excluded: {bad[:6]}')
