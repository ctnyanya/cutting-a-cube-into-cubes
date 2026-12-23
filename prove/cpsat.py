"""Second method: the general constraint solver CP-SAT searches directly, without weight certificates.
Usage: python3 cpsat.py SIDE SECONDS THREADS [MODE] [K]
With K the question is "can the cube be cut into at most K cubes?"; the answer "impossible" proves at least K+1.
MODE raw  : only the conditions of the problem (default)
MODE push : also use the pushing lemma (PROOF.md, section 2)
MODE push8: also use the eight-cube lemma (PROOF.md, section 6)
Cuttings are written to ../data/cuts/nN.json as a list of [side, x, y, z] with coordinates starting at 0."""
import sys,time,json,itertools,os
from ortools.sat.python import cp_model
n,TL,W=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); mode=sys.argv[4] if len(sys.argv)>4 else 'raw'
ok=lambda s,v: mode=='raw' or s==n-1 or not(v==1 or n-s-v==1)
T=[(s,)+p for s in range(2,n) for p in itertools.product([v for v in range(n-s+1) if ok(s,v)],repeat=3)]
m=cp_model.CpModel(); x=[m.NewBoolVar('') for _ in T]; cov={}
for v,(s,a,b,c) in zip(x,T):
    for i in range(s):
        for j in range(s):
            for k in range(s): cov.setdefault((a+i,b+j,c+k),[]).append(v)
for L in cov.values(): m.AddAtMostOne(L)
ones=n**3-sum(t[0]**3*v for t,v in zip(T,x)); total=ones+sum(x); m.Add(ones>=0)
for p in [p for p in range(2,n) if n%p==0 and all(p%q for q in range(2,p))]:   # the gcd of the sides is 1
    m.Add(ones+sum(v for t,v in zip(T,x) if t[0]%p)>=(8 if mode=='push8' else 1))
K=int(sys.argv[5]) if len(sys.argv)>5 else None
if K: m.Add(total<=K)
else: m.Minimize(total)
S=cp_model.CpSolver(); S.parameters.num_workers=W; S.parameters.max_time_in_seconds=TL; t0=time.time(); r=S.StatusName(S.Solve(m))
if K: print(f'side {n} [{mode}] at most {K} cubes:',{'INFEASIBLE':f'impossible, so at least {K+1}','OPTIMAL':'possible','FEASIBLE':'possible'}.get(r,'timeout'),f'{time.time()-t0:.1f} s',flush=True)
elif r in('OPTIMAL','FEASIBLE'):
    P=[list(t) for t,v in zip(T,x) if S.Value(v)]; occ={(a+i,b+j,c+k) for s,a,b,c in P for i in range(s) for j in range(s) for k in range(s)}
    P+=[[1,a,b,c] for a in range(n) for b in range(n) for c in range(n) if (a,b,c) not in occ]
    print(f'side {n} [{mode}] {"proved optimal" if r=="OPTIMAL" else "timeout"}: {len(P)} cubes, lower bound {S.BestObjectiveBound():.0f}, {time.time()-t0:.1f} s',flush=True)
    f=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','data','cuts','n%d.json'%n)
    if not os.path.exists(f) or len(json.load(open(f)))>len(P): json.dump(P,open(f,'w'))
else: print(n,mode,r)
