module
public import Cubic31
public import Puncture17
public import Pack31
public import Reset31

/-! Distance alone forces the three weights in dimension ten.
There is no parity or projectivity hypothesis. -/
@[expose] public section
namespace ThreeWeight.General.Base31
open scoped Classical

theorem forced (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) :
    ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20 := by
  apply reset31 _ C hd hk
  apply even31
  · intro R h k inst
    exact Base17.residual R h k
  · intro D h inst
    refine le_trans (le_of_eq (congrArg Finset.card ?_)) (pairs24 D h)
    ext x
    simp only [Finset.mem_filter, light]

end ThreeWeight.General.Base31
