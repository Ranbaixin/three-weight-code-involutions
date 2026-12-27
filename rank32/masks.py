"""Independent direct check of the printed masks, ranks and restriction table."""
import re
from pathlib import Path

def multiply(a,b):
    out=0
    while b:
        if b%2:
            out ^= a
        a = (a<<1) ^ (0x25 if a&16 else 0)
        b >>= 1
    return out

def column(x,e,c):
    y=1
    for _ in range(e):
        y=multiply(x,y)
    return x + 32*(y^c)

def span(rows):
    L=[0]
    for r in rows:
        L.extend([r^x for x in L])
    return L

def rank(xs):
    B={}
    for y in xs:
        while y:
            i=y.bit_length()
            if i not in B:
                B[i]=y
                break
            y ^= B[i]
    return len(B)

if not __debug__:
    raise RuntimeError("Run without optimization")
here=Path(__file__).resolve().parent
source=(here/('ARGUMENT.md' if (here/'ARGUMENT.md').exists() else 'README.md')).read_text(encoding='utf-8')
entries=re.findall(r'^\| (3|5) \| (1|0) \| ([567]) \| (\d) \| ([\d, ]+) \|$',source,re.M)
assert len(entries)==14
for e in 3,5:
    for c in 0,1:
        columns=[column(x,e,c) for x in range(32)]
        parent=[sum(((m&x).bit_count()%2)<<j for j,x in enumerate(columns)) for m in range(1024)]
        assert len(set(parent))==1024
        assert {x.bit_count() for x in parent}=={0,12,16,20}
        assert columns.count(0)==1-c
        assert rank(x for x in parent if x.bit_count()==12)==10
        assert {x.bit_count() for x in parent[1:32]}=={16}
        seeds={(5,0),(10,10)}
        for ee,cc,kk,rr,rows in entries:
            if e!=int(ee) or c!=int(cc): continue
            k,r=int(kk),int(rr)
            masks=[int(a) for a in rows.split(', ')]
            assert len(masks)==k and rank(masks)==k
            D=span([parent[m] for m in masks])
            assert len(D)==len(set(D))==1<<k and D[0]==0
            A=[i for i,x in enumerate(D) if x.bit_count()==12]
            assert max(A)<(1<<r) and rank(A)==r
            if k==5: assert A==list(range(1,1<<r))
            print(f'e={e} c={c} k={k} r={r} A12={len(A)} max-low-index={max(A)}')
            if k==6 and not c:
                assert all(x&1==0 for x in D)
                punctured=[x>>1 for x in D]
                counts=tuple(sum(x.bit_count()==w for x in punctured) for w in (0,12,16,20))
                assert counts==(1,21,25,17)
                assert rank([x for x in punctured if x.bit_count()==12])==5
                print('punctured subcode A0 A12 A16 A20',*counts)
            seeds.add((k,r))
        pairs={(u+v,u) for k,r in seeds for u in range(r+1) for v in range(k-r+1)}
        expected={(k,r) for k in range(11) for r in range(k+1)
                  if (k<5 or k==5 and (c or r!=1) or k==6 and r>=5-c or
                      k==7 and r>=7-c or k>=8 and k==r)}
        assert pairs==expected
        assert len(pairs)==(29 if c else 26)
        print('attainable pairs',len(pairs))
