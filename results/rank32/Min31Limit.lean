module
public import Min31Counts
public import Min31Project
import all Universal
import all Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rank-independent criterion for generation by words below half the length. -/
@[expose] public section
namespace ThreeWeight.General.LowDual
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {n : ℕ} (C : Space n)

theorem slice_discriminant (b : ℤ) (wide : ∀ x : C, 2*(wt x.val : ℤ) ≤ n+b)
    (f : Form C) (ne : f ≠ 0) (h : Kills C f) :
    4 * ((n : ℤ) - 2 * (PairFibre C f).card + b * mult C 0) +
      (2 * mult C f - (b + 1))^2 ≤ (b + 1)^2 := by
  linarith [slice_bound C f h b wide, equal_bound C f, count_bound C f ne]

theorem span_below_of_pairs (b : ℤ) (wide : ∀ x : C, 2*(wt x.val : ℤ) ≤ n+b)
    (limit : ∀ f : Form C, f ≠ 0 →
      (b+1)^2 < 4 * ((n : ℤ) - 2 * (PairFibre C f).card + b * mult C 0)) :
    Submodule.span (ZMod 2) (low C) = ⊤ := by
  apply span_low C
  intro f h
  by_contra ne
  linarith [slice_discriminant C b wide f ne h, limit f ne, sq_nonneg (2 * mult C f - (b+1))]

theorem span_below_of_codim {r : ℕ} (D : Space n) (h : D ≤ C)
    (rank : Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) D + r)
    (sep : DistinctSums C) (b : ℤ) (wide : ∀ x : D, 2*(wt x.val : ℤ) ≤ n+b)
    (strict : (b+1)^2 < 4 * ((n : ℤ) - 2 * 2^r + b * mult D 0)) :
    Submodule.span (ZMod 2) (low D) = ⊤ := by
  apply span_below_of_pairs D b wide
  intro f _
  have z : ((PairFibre D f).card : ℤ) ≤ 2^r := by
    exact_mod_cast project_bound C D h rank sep f
  linarith


end
end ThreeWeight.General.LowDual
