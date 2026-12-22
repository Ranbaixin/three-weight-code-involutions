module
public import Arbitrary
public import ComplementTransfer

/-! The unrestricted self-complementary corollary, without an automorphism. -/
@[expose] public section
namespace ThreeWeight
open scoped Classical

theorem interval_iff (C : Code) :
    AdjoinOnes.Interval 20 4 C ↔ AllowedWeights C := by
  constructor
  · intro h x hx
    obtain ⟨l,r,v⟩ := h x.val x.property (fun e => hx (Subtype.ext e))
    change AdjoinOnes.wt x.val = 20 ∨ AdjoinOnes.wt x.val = 24 ∨ AdjoinOnes.wt x.val = 28
    omega
  intro h x hx nz
  have e := h ⟨x,hx⟩ (fun a => nz (congrArg Subtype.val a))
  change AdjoinOnes.wt x = 20 ∨ AdjoinOnes.wt x = 24 ∨ AdjoinOnes.wt x = 28 at e
  omega

theorem maximum_self_complementary_arbitrary :
    IsGreatest {k : ℕ | ∃ C : Code, (1 : Word) ∈ C ∧
      (∀ x ∈ C, x ≠ 0 → 20 ≤ weight x ∧ 4 ∣ weight x) ∧
      Module.finrank (ZMod 2) C = k} 9 := by
  have e : IsGreatest {k : ℕ | ∃ C : Code, AdjoinOnes.Interval 20 4 C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
    simp only [interval_iff]
    exact maximum_arbitrary_columns
  have h := AdjoinOnes.maximum_transfer (n:=48) (d:=20) (q:=4)
    (by decide) (by decide) (by decide) (by decide) _ e
  obtain ⟨D,⟨one,w⟩,dim⟩ := h.1
  refine ⟨⟨D,one,w,dim⟩,?_⟩
  rintro _ ⟨C,a,b,rfl⟩
  exact h.2 ⟨C,⟨a,b⟩,rfl⟩

end ThreeWeight
