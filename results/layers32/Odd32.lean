module
public import Odd32Check3
public import Odd32Check5

/-! The two-parent theorem closes the universal covering argument. -/
@[expose] public section
namespace ThreeWeight.General.Odd32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem all_odd (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) : OddBound D := by
  rcases parent_exhaustion D (Parent32.forced D hd hk) hk with e | e
  · exact odd_pull e Check3.odd
  · exact odd_pull e Check5.odd

end
end ThreeWeight.General.Odd32
