"""Finite path and distance checks for When the Mirror Breaks, section 7.
Run with Python 3.10+ using -I -X utf8. No external dependencies.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import runpy

def check(test):
    if not test:
        raise ValueError("Unexpected path or distance")

def pairs(values):
    # Search BOTH inventories directly. Equal entries of a row are indistinguishable.
    @lru_cache(None)
    def extend(left, right, gap):
        if not left:
            return (((), ()),) if not right and gap == 0 else ()
        out = []
        for i, x in enumerate(left):
            if x <= gap or i and x == left[i-1]:
                continue
            for j, y in enumerate(right):
                if j and y == right[j-1]:
                    continue
                h = gap + y - x
                if len(left) > 1 and h <= 0:
                    continue
                for a,b in extend(left[:i]+left[i+1:],right[:j]+right[j+1:],h):
                    out.append(((x,)+a,(y,)+b))
        return tuple(out)
    return set(extend(values, values, 0))

def weighting(a,b):
    word = tuple(x for ab in zip(a,b) for x in ab)
    r = [0]
    for x in word:
        r.append(x-r[-1])
    check(r[-1]==0 and min(r[1:-1])>0)
    check(tuple(x+y for x,y in zip(r,r[1:]))==word)
    return tuple(r[1:-1])

def distances(a,b):
    # Exhaust all single swaps and all ordered pairs of swaps on the full row.
    # For <=4 mismatches a constructive repair takes at most 3 swaps.
    t = b[::-1]
    h = sum(x!=y for x,y in zip(a,t))
    check(2<=h<=4 and sorted(a)==sorted(t))
    def neighbors(row):
        for i,j in combinations(range(len(row)),2):
            if row[i]==row[j]:
                continue
            z=list(row)
            z[i],z[j]=z[j],z[i]
            yield tuple(z)
    first = set(neighbors(a))
    if t in first:
        return h,1
    if first.intersection(neighbors(t)):
        return h,2
    check(h==4)
    return h,3

if __name__=="__main__":
    halves=runpy.run_path(str(Path(__file__).with_name('crosscheck.py')))['halves']
    for tag, core, counts in [
        ('Section 3',(12,14,14,14,19,24,29),{(2,1):8,(3,2):8,(4,3):16}),
        ('Theorem 2',(7,9,9,14,14,19,24),{(4,2):16,(4,3):16})]:
        for m in (2,3,4):
            L=(2,)*m+core
            P=pairs(L)
            if m==2:
                check(P==halves(L))
            W={weighting(a,b) for a,b in P}
            check(len(P)==len(W)==32)
            for a,b in P:
                check((b[::-1],a[::-1]) in P and weighting(b[::-1],a[::-1])==weighting(a,b)[::-1])
            U=sorted({min(w,w[::-1]) for w in W})
            check(len(U)==16 and all(w!=w[::-1] for w in W))
            D=Counter(distances(a,b) for a,b in P)
            check(D==counts)
            print('PASS',tag,'m =',m,'ordered =',len(P),'up to reversal =',len(U),'(mismatches,swaps)',dict(sorted(D.items())))
            if m==2 and tag=='Theorem 2':
                for row in U:
                    print('  '+','.join(map(str,row)))
