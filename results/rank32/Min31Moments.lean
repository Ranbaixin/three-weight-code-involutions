module
public import Min31ProjectDefs
public import LowDualMult
public import LowDualSpan
import all Universal
import all Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An integer necessary condition for a functional to vanish on the light words. -/
@[expose] public section
namespace ThreeWeight.General.LowDual
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {n : ℕ} (C : Space n)

def orderedCount (f : Form C) : ℤ :=
  ((univ.filter fun p : Fin n × Fin n => coord C p.1 + coord C p.2 = f).card : ℤ)

private theorem wave_coeff [Fintype C] {I : Type} [Fintype I] (A : I → Form C)
    (f : Form C) :
    (∑ x : C, (∑ i : I, sign (A i x)) * sign (f x)) =
    (Fintype.card C : ℤ) * ((univ.filter fun i => A i = f).card : ℤ) := by
  have orth (b : Form C) :
      ∑ x : C, sign (b x) * sign (f x) = if b = f then (Fintype.card C : ℤ) else 0 := by
    have e : (∀ x, (b+f).toAddMonoidHom x = 0) ↔ b = f := by
      constructor
      · intro h
        exact LinearMap.ext fun x =>
          (by decide : ∀ u v : ZMod 2, u+v = 0 → u = v) _ _ (h x)
      · rintro rfl x
        exact (by decide : ∀ u : ZMod 2, u+u = 0) _
    have r := orthogonal (b+f).toAddMonoidHom
    simp only [e] at r
    simp only [← sign_add]
    exact r
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [orth]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

private theorem first_row [Fintype C] (f : Form C) :
    (∑ x : C, F C x * sign (f x)) = (Fintype.card C : ℤ) * mult C f :=
  wave_coeff C (coord C) f

private theorem second_row [Fintype C] (f : Form C) :
    (∑ x : C, (F C x)^2 * sign (f x)) = (Fintype.card C : ℤ) * orderedCount C f := by
  let A (p : Fin n × Fin n) := coord C p.1 + coord C p.2
  have e (x : C) : (F C x)^2 = ∑ p, sign (A p x) := by
    simp only [F,sq,Fintype.sum_prod_type,A,LinearMap.add_apply,sign_add,← mul_sum,← sum_mul]
    rfl
  simp_rw [e]
  exact wave_coeff C A f

theorem slice_bound (f : Form C) (h : Kills C f) (b : ℤ)
    (wide : ∀ x : C, 2*(wt x.val : ℤ) ≤ n + b) :
    orderedCount C 0 - orderedCount C f ≤ b * (mult C f - mult C 0) := by
  let _ : Fintype C := Fintype.ofFinite C
  have point (x : C) :
      (F C x)^2 * sign ((0 : Form C) x) - (F C x)^2 * sign (f x) ≤
        b * (F C x * sign (f x) - F C x * sign ((0 : Form C) x)) := by
    rw [LinearMap.zero_apply, show sign 0 = 1 by rfl]
    by_cases hh : f x = 0
    · simp [hh,sign]
    have lo : 0 ≤ F C x + b := by rw [F_eq]; linarith [wide x]
    have hi : F C x ≤ 0 := by
      have nh : ¬2 * wt x.val < n := fun hx => hh (h x hx)
      rw [F_eq]; omega
    rw [show sign (f x) = -1 by simp [sign,hh]]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hi lo]
  have bound := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,first_row,first_row,second_row,
    second_row,← mul_sub,← mul_sub,mul_left_comm b] at bound
  exact le_of_mul_le_mul_left bound (by exact_mod_cast Fintype.card_pos)


end
end ThreeWeight.General.LowDual
