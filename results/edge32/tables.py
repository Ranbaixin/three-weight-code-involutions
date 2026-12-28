"""Rebuild the two elementary, kernel-checkable table certificates from field arithmetic."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import re
ROOT=Path(__file__).resolve().parent
def mask(s):return sum(1<<i for i in s)
def mul(a,b):
    c=0
    while b:
        if b&1:c^=a
        b>>=1
        a<<=1
        if a&32:a^=37
    return c
def power(x,e):
    y=1
    for _ in range(e):y=mul(y,x)
    return y
def span(rows):
    W=[0]
    for r in rows:W+=[w^r for w in W]
    return W
def packed(table):return sum(w<<(32*i) for i,w in enumerate(table))
def generate(e):
    I=range(32)
    cols=[x | power(x,e)<<5 for x in I]
    def transpose(c):return [mask(x for x in I if c[x]>>i&1) for i in range(10)]
    orig=transpose(cols)
    sep=(ROOT/'Sep32Defs.lean').read_text().split(f'def rows{e} ')[1].split('def D')[0]
    assert [int(x.replace(',','')[::-1],2) for x in re.findall(r'!\[([01,]+)\]',sep)][1:]==orig
    cols[0]=32
    assert len(set(cols))==32 and 0 not in cols
    rows=transpose(cols)
    L=span(rows[:5])
    Q=span(rows[5:])
    W=[a^b for a in L for b in Q]
    hist=Counter(x.bit_count() for x in W)
    assert hist=={0:1,12:150,13:160,16:271,17:256,20:90,21:96}
    assert all((x&1)==x.bit_count()%2 for x in W)
    assert len(set(W))==1024
    mi=[mask(t for t,x in enumerate(W) if x.bit_count()==20 and not(x>>i&1)) for i in I]
    assert sum(not (a&b&c&d) for a,b,c,d in combinations(mi,4))==10085
    def hits(words):
        A=[x for x in words if x.bit_count()==20]
        return sum(all(q&x for x in A) for q in map(mask,combinations(I,4)))
    assert hits(W)==10085
    assert hits(span(orig))=={3:930,5:1085}[e]
    print('Y'+str(e),' '.join('%08x'%w for w in rows),dict(sorted(hist.items())),'T=10085')
    header=f"""module
public import Edge32Spectrum

/-! The ten generator rows and two independent tables of 32 linear combinations. -/
@[expose] public section
namespace ThreeWeight.General.Edge32.Y{e}
open Sep32 Sharp32 Sharp32.Orbit32 Mass32 Deep32 Hyper32 Odd32 Odd32.Tables Hit32
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384

def C : Space 32 := modified rows{e}
def linear : ℕ := {packed(L):#x}
def quadratic : ℕ := {packed(Q):#x}
"""
    sections=[header]
    for name,k in [('linear',0),('quadratic',5)]:
        sections.append(f"""
private theorem {name}_mem (i : I) : digits (load {name} i) ∈ shifted (change rows{e}) 0 := by
  apply in_table (by decide +kernel : ∀ j : I, load {name} j = five j
    (load {name} 1) (load {name} 2) (load {name} 4) (load {name} 8) (load {name} 16))
""")
        for i in range(k,k+5):sections.append(f'  · exact Submodule.subset_span ⟨{i}, funext (by decide +kernel)⟩\n')
    sections.append(f"""
theorem words (x : W) :
    x ∈ C ↔ ∃ a b : I, x = digits (bits linear quadratic a b) :=
  span_words (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) linear_mem quadratic_mem x

theorem full : Projective C := projective rows{e} (by decide +kernel)

theorem parity_zero : parityAt C 0 := parity words (by decide +kernel)

private theorem values : histogramTest linear quadratic := by decide +kernel

theorem profile : far C ∧ Module.finrank B C = 10 ∧ Spectrum C :=
  distribution (by decide +kernel) (by decide +kernel) (by decide +kernel)
    words (by decide +kernel) values

end
end ThreeWeight.General.Edge32.Y{e}
""")
    out=ROOT/f'Edge32Code{e}.lean'
    assert out.read_bytes()==''.join(sections).encode(),out.name
    m=',\n    '.join(hex(x) for x in mi)
    text=f"""module
public import Edge32Code{e}

/-! Check the 32 coordinate masks against all 1024 words, then count four-sets. -/
@[expose] public section
namespace ThreeWeight.General.Edge32.Y{e}
open Hit32 Odd32
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384

private def missed : I → ℕ :=
  ![{m}]

private theorem correct : bitSpec missed linear quadratic := by decide +kernel

theorem hits_four : transversals C = 10085 := by
  rw [compute words correct]
  decide +kernel

theorem example_proof : Example C := example_of profile full hits_four

end
end ThreeWeight.General.Edge32.Y{e}
"""
    assert (ROOT/f'Edge32Hit{e}.lean').read_bytes()==text.encode(),e
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run Python without optimization')
    for e in [3,5]:generate(e)
