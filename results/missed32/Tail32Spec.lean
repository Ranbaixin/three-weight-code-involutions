module
public import Mark32Radius

/-! A local condition on the last two distance layers after clearing a mark. -/
@[expose] public section
namespace ThreeWeight.General.Bisect32
open Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32

def Tail (C : Space 32) : Prop :=
  ∀ i : Fin 32, Pin32.uncovered C i → ∀ y : W,
    (∀ x : C, 11 ≤ wt (x.val + y)) →
      ∃ x : C, wt (Pin32.clear i (x.val + y + ones)) ≤ 1

end ThreeWeight.General.Bisect32
