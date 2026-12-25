module
public import Min31Subgroup
import all Min31Moments
import all Universal
import all Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An integral tangent inequality for light-word spans. -/
@[expose] public section
namespace ThreeWeight.General.LowDual
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {n : ℕ} (C D : Space n)

/-- Codimension obstruction for the span of words strictly below half length.
It only requires an upper weight bound on the parent and a squared deviation
bound on the nonzero words of the subcode containing these light words.
The parameter j can be chosen after the codimension is known. -/
theorem quotient_moment (h : D ≤ C) (contains : ∀ x ∈ C, 2 * wt x < n → x ∈ D)
    (a b j : ℤ) (hb : 0 ≤ b) (hj : 0 < j)
    (wide : ∀ x : C, 2 * (wt x.val : ℤ) ≤ n+b)
    (bound : ∀ x : D, x ≠ 0 → ((n:ℤ) - 2 * wt x.val)^2 ≤ a)
    (large : b ≤ 2*j*2^(Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) D)) :
    (2:ℤ)^Module.finrank (ZMod 2) C * (2*(n+b*mult C 0)-b*(j+1)) ≤
      2*(2^Module.finrank (ZMod 2) D * a + n^2 - a) := by
  let t : ℤ := 2^(Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) D)
  have fac : (2:ℤ)^Module.finrank (ZMod 2) C =
      t*2^Module.finrank (ZMod 2) D := by
    unfold t
    rw [← pow_add, Nat.sub_add_cancel (Submodule.finrank_mono h)]
  have z : (n:ℤ) ≤ orderedCount C 0 := by
    linarith only [restriction_collision C D h 0 0]
  have e := mul_le_mul_of_nonneg_left (restriction_collision C D h 0 j) hb
  have extra := mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr z)
  have step : t*(2*(n+b*mult C 0)-b*(j+1)) ≤
      2*(t*(orderedCount C 0 + b*mult C 0) - b*mult D 0) := by
    apply le_of_mul_le_mul_left _ hj
    unfold t
    linarith only [e, extra]
  have first := subgroup_moment C D h contains a b wide bound
  rw [fac] at first ⊢
  have k := mul_le_mul_of_nonneg_left step
    (show (0:ℤ) ≤ 2^Module.finrank (ZMod 2) D from pow_nonneg (by decide) _)
  linarith only [first,k]

end
end ThreeWeight.General.LowDual
