"""Checks the cuttings (first program: cell by cell). Paints every unit cell covered by a cube; every cell must be painted exactly once.
Usage: python3 check_cuts.py            checks all files in ../data/cuts"""
import json,glob,os,re
from math import gcd
from functools import reduce
from collections import Counter
here=os.path.dirname(os.path.abspath(__file__))
for f in sorted(glob.glob(here+'/../data/cuts/n*.json'),key=lambda f:int(re.search(r'n(\d+)\.json',f)[1])):
    n=int(re.search(r'n(\d+)\.json',f)[1]); P=json.load(open(f)); paint=Counter()
    for s,x,y,z in P:
        assert 1<=s<n,'bad side'
        for a in range(s):
            for b in range(s):
                for c in range(s): paint[x+a,y+b,z+c]+=1
    want={(x,y,z) for x in range(n) for y in range(n) for z in range(n)}
    assert set(paint)==want,'a cell is not covered, or a cube sticks out'
    assert max(paint.values())==1,'a cell is covered twice'
    assert reduce(gcd,[t[0] for t in P])==1,'the sides have a common divisor'
    print(f'side {n:2d}: {len(P):3d} cubes, OK. Number of cubes of each side:',dict(sorted(Counter(t[0] for t in P).items())))
