"""Checks the written proof for side 7 (PROOF.md, section 5).
The 27 red cells correspond to the 27 faces of a cube {0,1}^3 (8 corners, 12 edges, 6 squares, 1 whole cube):
'0' = low end, '1' = high end, '*' = middle (both ends). Checks every fact used in the proof, then enumerates all placements of the 3-cubes."""
import itertools
from collections import defaultdict
C=lambda s,p:{(p[0]+i,p[1]+j,p[2]+k) for i in range(s) for j in range(s) for k in range(s)}
parts=list(itertools.product('0*1',repeat=3)); V=lambda R:set(itertools.product(*[('0','1') if c=='*' else (c,) for c in R]))
red=lambda R:tuple({'0':1,'*':3,'1':5}[c] for c in R)            # face -> red cell (coordinates from 0)
three=lambda Q:C(3,tuple({'0':0,'*':2,'1':4}[c] for c in Q))       # face -> pushed 3-cube
twos=lambda R:[C(2,p) for p in itertools.product(*[{'0':(0,),'*':(2,3),'1':(5,)}[c] for c in R])]  # the 2-cubes that cover this red cell
reds={red(R) for R in parts}; assert len(reds)==27
for R in parts:
    assert three(R)&reds=={red(R)} and all(t&reds=={red(R)} for t in twos(R))
assert sorted(sum((twos(R) for R in parts),[]),key=sorted)==sorted((C(2,p) for p in itertools.product((0,2,3,5),repeat=3)),key=sorted)
# Fact 1: two 3-cubes are disjoint <=> their faces have no common corner
assert all((not three(P)&three(Q))==(not V(P)&V(Q)) for P in parts for Q in parts)
# The 4-cube in corner 000 is disjoint from a 3-cube <=> the face does not contain 000; the same (=>) for 2-cubes
O=('0','0','0'); four=C(4,(0,0,0))
assert all((not four&three(Q))==(O not in V(Q)) for Q in parts) and all((not four&t)==(O not in V(R)) for R in parts for t in twos(R))
print('correspondence OK')
# Fact 2: no 2-cube fits on the red cell of R if and only if R is tiled by faces of 3-cubes
tiled=lambda R,Qs:set().union(*[V(Q) for Q in Qs if V(Q)<=V(R)],set())==V(R)
for name,base,avail,rest in (('no 4-cube',0,parts,27),('one 4-cube',63,[P for P in parts if O not in V(P)],19)):
    best={}; cnt=defaultdict(int)
    def rec(i,Qs,occ):
        k=len(Qs); cells=set().union(*[three(Q) for Q in Qs],four if base else set())
        t=sum(tiled(R,Qs) for R in avail); free=sum(any(not b&cells for b in twos(R)) for R in avail)
        assert free==rest-t,(Qs,free,t)
        n=343-base-26*k-7*(rest-t); cnt[k]+=1
        if k not in best or n<best[k][0]: best[k]=(n,t,Qs)
        for j in range(i,len(avail)):
            if not V(avail[j])&occ: rec(j+1,Qs+[avail[j]],occ|V(avail[j]))
    rec(0,[],set())
    for k in sorted(best): print(f'{name}, {k} 3-cubes: {cnt[k]:5d} placements, at least {best[k][1]:2d} tiled faces, at least {best[k][0]} cubes in total',['/'.join(''.join(q) for q in best[k][2])] if best[k][0]==66 else '')
    assert min(b[0] for b in best.values())==66
print('at least 66 cubes in every case')
