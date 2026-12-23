# Usage: python3 walk13.py   (needs ortools and highspy)
# Spot check of the case distinction for side 13 (second method): follow actual cuttings down the tree of cases. Every step
# must be possible, and all cubes of the cutting must be allowed in the case that is reached.
import sys,json,random,os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
sys.argv=['x','13','109','1','1','../data/cpsat/order13.txt','/dev/null']
exec(open('../prove/cpsat_order.py').read().split("if __name__")[0])
old={}
for l in open('../data/cpsat/n13.txt'): a=l.rstrip('\n').split('\t'); old[a[0]]=(a[1],tuple(map(int,a[3].split(','))) if len(a)>3 else None)
rnd=random.Random(1); cnt={}; deep=0
def rand_cut():
    S=[]; L=ALL[:]; rnd.shuffle(L); L.sort(key=lambda t:-t[0]*rnd.random())
    for t in L:
        if all(apart(t,u) for u in S): S.append(t)
    return S
real=[[tuple(t) for t in json.load(open(f)) if t[0]>1] for f in ['../data/cuts/n13.json']]
base=len(real)
for S in real+[rand_cut() for _ in range(1500)]:
    if S in real: g=rnd.choice(SYM); S=[act(g,t) for t in S]
    assert all(t in RANK or canon(t) in CLASS for t in S)
    k=min(RANK.get(canon(t),len(ORDER)) for t in S)
    if k<len(ORDER): g=next(g for g in SYM for t in S if act(g,t)==ORDER[k]); S=[act(g,t) for t in S]
    j=(k,())
    while True:
        fix,T,G=state(j); Ts=set(T); assert set(S)<=Ts and set(fix)<=set(S),(key(j))
        r,b=old[key(j)]
        if r=='impossible': break
        h=next((g for g in G if b in {act(g,t) for t in S}),None)
        if h: S=[act(h,t) for t in S]; j=(k,j[1]+(('+',b),))
        else: j=(k,j[1]+(('-',b),))
    deep=max(deep,len(j[1])); cnt[k]=cnt.get(k,0)+1
print(f'{base} known and 1500 random cuttings all reach a leaf; greatest depth {deep}; {len(cnt)} different cases reached, hard cases 33/34/35: {[cnt.get(k,0) for k in(33,34,35)]}')
