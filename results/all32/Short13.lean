module
public import Puncture32Residual
public import Residue19Moment
import all Residue19Moment
import Mathlib.Tactic.Linarith

/-! A short second-moment obstruction. No enumeration of codes is required. -/
@[expose] public section
namespace ThreeWeight.General.Shorten
open Finset Short19 Parent32
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

private def bound (w : ℕ) : ℤ :=
  let f := (13:ℤ) - 2*w
  f^2 + 2*f

private theorem lower (C : Space 13) [Fintype C] :
    13 * (Fintype.card C : ℤ) ≤ ∑ x : C, bound (wt x.val) := by
  have h (x : C) : bound (wt x.val) =
      13 + 2 * coeff univ x.val 1 + 2 * coeff univ x.val 2 := by
    obtain ⟨a,b,_,_⟩ := expansion C x
    norm_num only [Nat.cast_ofNat] at a b
    unfold bound
    linarith
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
    nsmul_eq_mul,card_univ]
  linarith [positive C 1,positive C 2]

private theorem at_most_one (C : Space 13) (h : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val) :
    ∃ u : C, ∀ x : C, wt x.val = 12 → x = u := by
  by_cases ex : ∃ u : C, wt u.val = 12
  · obtain ⟨u,hu⟩ := ex
    refine ⟨u,fun x hx => ?_⟩
    by_contra he
    have n : x + u ≠ 0 := by
      intro e
      apply he
      apply Subtype.ext
      funext i
      have := congrFun (congrArg Subtype.val e) i
      exact (by decide : ∀ a b : ZMod 2, a+b=0 → a=b) _ _ this
    have upper : wt x.val + wt u.val + wt (x+u).val ≤ ∑ _i : Fin 13, 2 := by
      simp only [wt,card_filter,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      exact (by decide : ∀ a b : ZMod 2,
        (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) +
        (if a+b ≠ 0 then 1 else 0) ≤ 2) (x.val i) (u.val i)
    norm_num at upper
    have : 6 ≤ wt (x.val + u.val) := h _ n
    omega
  exact ⟨0,fun x hx => (ex ⟨x,hx⟩).elim⟩

theorem no_even_13 (C : Space 13) (even : ∀ x : C, 2 ∣ wt x.val)
    (h : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val) (hk : Module.finrank (ZMod 2) C = 5) : False := by
  let : Fintype C := Fintype.ofFinite C
  have n : Fintype.card C = 32 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,hk]
    decide
  have no10 (x : C) : wt x.val ≠ 10 := by
    intro he
    obtain ⟨R,hr,_,_⟩ := puncture_residual (k := 4) (m := 3) C h hk x
      (by omega) (by omega) (by omega)
    have small := R.finrank_le
    rw [Module.finrank_pi,Fintype.card_fin] at small
    omega
  obtain ⟨u,hu⟩ := at_most_one C h
  have row (x : C) (_ : x ∈ univ) : bound (wt x.val) ≤
      3 + (if x = 0 then 192 else 0) + (if x = u then 96 else 0 : ℤ) := by
    by_cases hx : x = 0
    · subst x
      have w0 : wt (0:C).val = 0 := by simp [wt]
      rw [w0,show bound 0 = 195 by decide, ite_eq_left rfl]
      split <;> decide
    have top : wt x.val ≤ 13 := (card_filter_le _ _).trans (by simp)
    have := even x
    have d := h x hx
    have ten := no10 x
    rcases (show wt x.val = 6 ∨ wt x.val = 8 ∨ wt x.val = 12 by omega) with w|w|w
    · rw [w,show bound 6 = 3 by decide]; omega
    · rw [w,show bound 8 = 3 by decide]; omega
    · rw [w,show bound 12 = 99 by decide,hu x w,ite_eq_left rfl]; omega
  have hi := sum_le_sum row
  have lo := lower C
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',
    mem_univ,ite_eq_left,n] at hi
  rw [n] at lo
  norm_num at hi lo
  omega

end
end ThreeWeight.General.Shorten
