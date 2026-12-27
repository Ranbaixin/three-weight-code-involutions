module
public import Energy
import all Energy
import all Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace ThreeWeight.PairEnergy
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable (C : Code)

private theorem eqzero (a b : Label C) : a+b=0 ↔ a=b := by
  constructor
  · intro h
    apply AddMonoidHom.ext
    intro x
    exact (by decide : ∀ u v : ZMod 2, u+v=0 → u=v) _ _ (DFunLike.congr_fun h x)
  · rintro rfl
    apply AddMonoidHom.ext
    intro x
    exact (by decide : ∀ u : ZMod 2, u+u=0) (a x)

theorem plane_bound (a b : Label C) (dim : Module.finrank (ZMod 2) C = 8)
    (hw : AllowedWeights C) (u : a ≠ 0) (v : b ≠ 0) (w : a ≠ b) :
    count C 0 + count C a + count C b + count C (a+b) ≤ 25 := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have size : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),dim,ZMod.card]
    decide
  have ab : a+b ≠ 0 := mt (eqzero C a b).mp w
  let h (x : C) := sign ((0 : Label C) x) + sign (a x) + sign (b x) + sign ((a+b) x)
  have r (x : C) : wave C x * h x ≤ 8 * h x + if x = 0 then 4480 else 0 := by
    have e := square C x
    rw [signed_eq] at e
    by_cases hx : x = 0
    · subst x; simp [weight] at e; simp [h,sign]; omega
    rw [ite_eq_right hx,add_zero]
    apply mul_le_mul_of_nonneg_right
    · rcases hw x hx with t|t|t <;> norm_num [t] at e <;> omega
    · simp only [h,AddMonoidHom.add_apply,AddMonoidHom.zero_apply,sign_add]
      exact (by decide : ∀ i j : ZMod 2, 0 ≤ sign 0 + sign i + sign j + sign i * sign j) _ _
  have e := sum_le_sum (s := (univ : Finset C)) (fun x _ => r x)
  rw [sum_add_distrib, ← mul_sum] at e
  have ht : ∑ x, h x = (256 : ℤ) := by
    simp only [h,sum_add_distrib,char,ite_eq_right u,ite_eq_right v,ite_eq_right ab,size]
    simp
  rw [ht] at e
  simp only [h,mul_add,sum_add_distrib,transform,size] at e
  simp at e
  omega
end
end ThreeWeight.PairEnergy
