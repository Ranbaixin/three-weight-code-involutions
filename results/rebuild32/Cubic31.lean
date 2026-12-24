module
public import Heavy31
public import Lift4
import all Residue19Moment
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two gaps at 14 and 18 make the cubic bound tight. We first
state the argument with explicit auxiliary estimates, then discharge
them in the independent solution module. -/
@[expose] public section
namespace ThreeWeight.General.Base31
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {C : Space 31}

open Short19

def polynomial (w : ℕ) : ℤ := 4 * (12 - (w:ℤ)) * (16 - w) * (20 - w)

private theorem average (C : Space 31) [Fintype C] :
    (Fintype.card C : ℤ) * 15 ≤ ∑ x : C, polynomial (wt x.val) := by
  have row (x : C) :
      polynomial (wt x.val) = 15 + 15 * coeff univ x.val 1 + 3 * coeff univ x.val 2 +
        3 * coeff univ x.val 3 := by
    obtain ⟨a,b,c,_⟩ := expansion C x
    norm_num only [Nat.cast_ofNat] at a b c
    unfold polynomial
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination -30*a - 3*b - c
  simp only [row,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ]
  linarith only [positive C 1,positive C 2,positive C 3]

private theorem table31 : ∀ w : Fin 32, 12 ≤ w.val → 2 ∣ w.val → w.val ≠ 14 → w.val ≠ 18 →
    polynomial w.val ≤ 0 ∧ (polynomial w.val = 0 →
      w.val = 12 ∨ w.val = 16 ∨ w.val = 20) := by decide +kernel

theorem cubic_bound (C : Space 31)
    (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (he : ∀ x : C, 2 ∣ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10)
    (no14 : ∀ x : C, wt x.val ≠ 14) :
    ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20 := by
  let _ : Fintype C := Fintype.ofFinite _
  have bound := average C
  have card : (Fintype.card C : ℤ) = 1024 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,hk]
    decide
  have row (x : C) (hx : x ≠ 0) := table31 ⟨wt x.val,by
    have := size_missed x.val
    omega⟩ (hd x hx) (he x) (no14 x) (no18 hd he hk no14 x)
  let vmax (x : C) : ℤ := if x = 0 then 15360 else 0
  have high (x : C) (_ : x ∈ univ) : polynomial (wt x.val) ≤ vmax x := by
    by_cases hx : x = 0
    · subst x; norm_num [vmax,wt,polynomial]
    simp only [vmax,ite_eq_right hx]
    exact (row x hx).1
  have eq : ∑ x : C, polynomial (wt x.val) = ∑ x : C, vmax x := by
    apply le_antisymm (sum_le_sum high)
    rw [card] at bound
    simpa [vmax] using bound
  intro x hx
  have hz := (sum_eq_sum_iff_of_le high).mp eq x (mem_univ x)
  simp only [vmax,ite_eq_right hx] at hz
  exact (row x hx).2 hz

theorem even31 (small : seventeen)
    (pairs : ∀ D : Space 31, (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) → ∀ [Fintype D],
      (univ.filter (light (C := D))).card ≤ 7)
    (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (he : ∀ x : C, 2 ∣ wt x.val) (hk : Module.finrank (ZMod 2) C = 10) :
    ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20 := by
  let _ : Fintype C := Fintype.ofFinite _
  have l := lift14 small C hd he hk
  have d : decomposed C := fun x hx => (l x hx).1
  have u := upper14 hd he d hk (pairs C hd)
  apply cubic_bound C hd he hk
  intro x hx
  have := (l x hx).2
  omega

end
end ThreeWeight.General.Base31
