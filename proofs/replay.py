"""Reproduce the mirror preprint. Python 3.10+ standard library only."""
from pathlib import Path
from itertools import product, combinations, permutations
from collections import Counter
from functools import lru_cache
import argparse, os, re, subprocess, tempfile, shutil, hashlib

HERE=Path(__file__).resolve().parent
OLD=['Interlacing','CommonMiddle','NearTie']
NEW=['MirrorBound','OneCopy','NoMirror','MirrorNine','SevenLonger','TwentyFour','MinimumCount']
CORE=(12,14,14,14,19,24,29)
def check(cond,message):
    if not cond: raise RuntimeError(message)

def interlaced(a,b):
    if sorted(a)!=sorted(b):return False
    u=v=0
    for i,(p,q) in enumerate(zip(a,b)):
        u+=p
        if u<=v:return False
        v+=q
        if i+1<len(a) and u>=v:return False
    return u==v

def rows(m):
    return ((14,19,14,14)+(2,)*m+(24,12,29),
            (29,12,19)+(2,)*m+(14,14,24,14))
def solve(L):
    @lru_cache(None)
    def f(M,r):
        if not M:return 1
        return sum(f(M[:i]+M[i+1:],x-r) for i,x in enumerate(M)
                   if (i==0 or x!=M[i-1]) and x>r)
    return f(tuple(sorted(L)),0)

def tests():
    for m in [*range(2,101),1000]:
        a,b=rows(m)
        check(sorted(a)==[2]*m+list(CORE) and interlaced(a,b),'interlacing')
        diff=[i for i,(x,y) in enumerate(zip(a,reversed(b))) if x!=y]
        check(diff==[1,len(a)-3] and a[1]==19 and a[-3]==24,'one swap')
        r=[0]
        for x,y in zip(a,b):r.extend([x-r[-1],y-(x-r[-1])])
        check(r[1:-1]==[14,15,4,8,6,13]+[1]*(2*m+1)+[13,11,3,9,15,14]
              and r[-1]==0,'residuals')
    print('PASS: two complete permutations, interlacing, gaps, one swap; m = 2..100 and 1000.')
    a,b=rows(2)
    check(solve(a)==0,'mirror found')
    count=0
    for p in set(permutations(a)):
        r=0
        for w in p:
            r=w-r
            if r<=0:break
        else:raise RuntimeError('positive permutation '+str(p))
        count+=1
    check(count==30240,'enumeration count')
    print('PASS: 30,240 distinct one-copy permutations at nine; none stays positive.')
    check(solve([2,2,7,7,7,9,9])>0 and solve([2,2,9,11,11,13,18,25])==0,'controls')
    check(not interlaced(a,a[::-1]),'forced mirror control')
    coeff=[c for c in product(range(-1,2),range(-3,4),*([range(-1,2)]*3))
           if sum(x*y for x,y in zip(c,(10,12,17,22,27)))==1]
    check(coeff==[(1,-3,0,0,1)],'signed equation')
    print('PASS: controls and all 567 bounded signed vectors; only',coeff[0],'gives +1.')
    for m in range(2,11):check(solve(rows(m)[0])==0,'positive permutation')
    print('PASS: independent dynamic program, m = 2..10. The universal claim is proved in Lean.')

def run(lean):
    p=shutil.which(lean)
    check(p,'Set --lean to the path to Lean 4.19.0.')
    p=str(Path(p).resolve())
    with tempfile.TemporaryDirectory(prefix='sail_nine_') as td:
        d=Path(td)
        for name in OLD+NEW+['AuditNine']:
            shutil.copyfile(HERE/(name+'.lean'),d/(name+'.lean'))
        def cmd(*args):
            proc=subprocess.run([p,*args],cwd=d,env=dict(os.environ,LEAN_PATH=str(d)),
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
            out=proc.stdout.strip()
            if proc.returncode or 'sorry' in out or 'error:' in out:raise RuntimeError(out)
            return out
        version=cmd('--version')
        print(version,flush=True)
        check('version 4.19.0,' in version or 'version 4.19.0)' in version,'Incorrect Lean version')
        for name in OLD+NEW:
            output=cmd('-o',name+'.olean',name+'.lean')
            if name=='MinimumCount':bounds=output
            print('PASS:',name,flush=True)
        audit=cmd('AuditNine.lean')+'\n'+bounds
        print(audit)
        axioms=re.findall(r"^'Nine\.(\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$",audit,re.M)
        names=[t for n in NEW for t in re.findall(r'^theorem (\w+)',(d/(n+'.lean')).read_text('utf8'),re.M)]
        check(len(names)==len(axioms)==len(set(names))==50 and set(names)==set(dict(axioms)),'Axiom coverage')
        for th,ax in axioms:
            check(not ax or set(ax.split(', '))<={'propext','Classical.choice','Quot.sound'},th)
        print('PASS: all ten modules and 50 new theorem audits. No extra axioms.')

if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('--lean',nargs='?',const='lean',help='Optional path to Lean 4.19.0')
    opt=args.parse_args()
    manifest=HERE/'SHA256SUMS.txt'
    if manifest.exists():
        for line in manifest.read_text('utf8').splitlines():
            h,f=line.split('  ',1)
            check(hashlib.sha256((HERE/f).read_bytes()).hexdigest()==h,f)
        print('PASS: SHA-256 manifest.')
    tests()
    subprocess.run([os.sys.executable,'-I','-X','utf8',str(HERE/'crosscheck.py'),'--pairs'],check=True)
    subprocess.run([os.sys.executable,'-I','-X','utf8',str(HERE/'pathcheck.py')],check=True)
    if opt.lean:run(opt.lean)
