"""Independent finite checks for the S.A.I.L. mirror preprint, v1.0.
Python 3.10+, standard library. Run with --wide for the bound of 32.
Distinct rows refer to sequences of values. All assertions are mandatory.
"""
from itertools import combinations, permutations, product
from collections import Counter,defaultdict
from functools import lru_cache
import sys

def check(ok):
    if not ok: raise ValueError("unexpected result")

def pair(a,b):
    if sorted(a)!=sorted(b):return False
    p=q=0
    for i,(x,y) in enumerate(zip(a,b)):
        p+=x
        if p<=q:return False
        q+=y
        if i<len(a)-1 and q<=p:return False
    return p==q

def halves(L):
    # Split a nine-wall pair at the center. Read four whole ranks
    # from either end, reversing and swapping the rows at the right.
    # Each partial inventory must leave room for its center value.
    heads=defaultdict(list)
    def extend(P,Q,A,B,g):
        if len(P)==4:
            heads[A,B,g].append((P,Q))
            return
        for i,x in enumerate(A):
            if x<=g or (i and A[i-1]==x):continue
            for j,y in enumerate(B):
                if y<=x-g or (j and B[j-1]==y):continue
                extend(P+(x,),Q+(y,),A[:i]+A[i+1:],B[:j]+B[j+1:],g+y-x)
    extend((),(),L,L,0)
    # A and B each hold five unspent entries. Remove the center
    # entries u,v, then the right heads must consume the four left.
    index=defaultdict(list)
    for (A,B,g),rows in heads.items():
        for P,Q in rows:index[tuple(sorted(P)),tuple(sorted(Q)),g].append((P,Q))
    out=set()
    for (A,B,g),rows in heads.items():
        for i,u in enumerate(A):
            if u<=g or (i and A[i-1]==u):continue
            for j,v in enumerate(B):
                if v<=u-g or (j and B[j-1]==v):continue
                key=(B[:j]+B[j+1:],A[:i]+A[i+1:],g+v-u)
                for R,S in index.get(key,()):
                    for P,Q in rows:
                        a=P+(u,)+S[::-1]
                        b=Q+(v,)+R[::-1]
                        check(pair(a,b) and tuple(sorted(a))==L)
                        out.add((a,b))
    return out

def mismatches(a,b):
    return sum(x!=y for x,y in zip(a,b[::-1]))

def arms(t):
    for p in sorted(set(permutations((9,9,14,t)))):
        for q in permutations((7,24,t)):
            a=b=0
            for i in range(3):
                a+=p[i]
                b+=q[i]
                if not a<b<a+p[i+1]:break
            else:yield p,q

def arm_check():
    L=(2,2,7,9,9,14,14,19,24)
    vec=[c for c in product(range(-1,2),range(-2,3),range(-2,3),range(-1,2),range(-1,2))
         if sum(x*y for x,y in zip(c,(5,7,12,17,22)))==1]
    check(vec==[(0,-2,-2,1,1),(1,-2,-1,0,1)])
    U,V=list(arms(14)),list(arms(19))
    check([len(U),len(V)]==[2,8])
    for m in (2,3,4,100):
        out=set()
        for left,right in [(U,V),(V,U)]:
            for (p,q),(r,s) in product(left,right):
                a=p+(2,)*m+s[::-1]
                b=q+(2,)*m+r[::-1]
                check(pair(a,b) and mismatches(a,b)==4)
                out.add((a,b))
        check(len(out)==32)
        if m==2:check(out==halves(L))
    print("PASS. Independent join at the center matches the 32 pairs from the two ends.")
    for t,U in [(14,U),(19,V)]:
        for p,q in U: print(t,p,q)
    print("PASS. All 32 pairs differ from a mirror at four positions. Checked m = 2,3,4,100.")

def gen(d,N):
    # Distinct singletons or two-term sums closer than d give a
    # mirror, by section 2 (a common term reduces to singletons).
    def step(c,pairs):
        if len(c)==9:
            yield c[2:]
            return
        for x in range(c[-1] if len(c)>2 else 2*d,N+1):
            if 0<x-c[-1]<d:continue
            new={x+y for y in c}
            if any(new.intersection({r+j for r in pairs}) for j in range(1-d,d) if j):continue
            yield from step(c+(x,),pairs|new)
    yield from step((d,d),{2*d})

def mirror(H,d):
    # Before the first noninitial d there is a path on longer
    # entries from 0 or d into (0,d). Conversely finish in sorted order.
    @lru_cache(None)
    def f(T,r):
        for i,x in enumerate(T):
            if x<=r or (i and x==T[i-1]):continue
            if x-r<d or f(T[:i]+T[i+1:],x-r):return True
        return False
    return f(H,0) or f(H,d)

@lru_cache(None)
def can(P,Q,g):
    if not P:return g>0
    for i,x in enumerate(P):
        if x<=g or (i and x==P[i-1]):continue
        for j,y in enumerate(Q):
            if y<=x-g or (j and y==Q[j-1]):continue
            if can(P[:i]+P[i+1:],Q[:j]+Q[j+1:],g+y-x):return True
    return False

@lru_cache(None)
def split(H,r):
    return tuple({(tuple(H[i] for i in s), tuple(v for i,v in enumerate(H) if i not in s))
                  for s in combinations(range(len(H)),r)})

def possible(H,d):
    # Section 4 forces one d on each side of a four-rank cut
    # (in opposite rows), plus the middle d in both rows.
    # Orient to put the four longer entries first as a submultiset.
    for P,S in split(H,4):
        a=sum(P)
        for Q,R in split(H,3):
            b=sum(Q)
            if 0<a-b<d and can(P,(d,)+Q,0) and can(R,(d,)+S,0):return True
            if d<a-b<2*d and can((d,)+Q,P,0) and can((d,)+S,R,0):return True
    return False

def search(d,N):
    n=0
    for H in gen(d,N):
        n+=1
        if not mirror(H,d) and possible(H,d):
            yield (d,d)+H
        if n%2000==0:split.cache_clear();can.cache_clear()
    print("d",d,"cap",N,"after spacing filters",n,flush=True)

if __name__=='__main__':
    arm_check()
    if "--pairs" in sys.argv:sys.exit(0)
    small=[v for d in range(2,13) for v in search(d,24)]
    check(small==[(2,2,7,9,9,14,14,19,24)])
    print("PASS. Unique integer list through 24:",small)
    if '--wide' in sys.argv:
        lists=list(search(2,32))
        hist=Counter()
        for L in lists:
            counts=Counter(mismatches(a,b) for a,b in halves(L))
            hist[min(counts)]+=1
            print(L,sorted(counts.items()))
        check(hist=={2:2,4:10})
        print("PASS. Minimum distances among twelve lists:",hist)
