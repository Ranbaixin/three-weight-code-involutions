module
public import Min31Collision
import all Min31Moments
import all Universal
import all Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A second moment for subcodes containing the light words. -/
@[expose] public section
namespace ThreeWeight.General.LowDual
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {n : ℕ} (C D : Space n)

private theorem moments_zero [Fintype C] :
    (∑ x : C, F C x) = (2:ℤ)^Module.finrank (ZMod 2) C * mult C 0 ∧
    (∑ x : C, (F C x)^2) = (2:ℤ)^Module.finrank (ZMod 2) C * orderedCount C 0 := by
  have a := first_row C 0
  have b := second_row C 0
  have ec : (Fintype.card C : ℤ) = 2^Module.finrank (ZMod 2) C := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  simp only [LinearMap.zero_apply, show sign 0 = 1 by rfl, mul_one, ec] at a b
  exact ⟨a,b⟩

private theorem outside_bound [Fintype C] [Fintype D] (h : D ≤ C)
    (contains : ∀ x ∈ C, 2 * wt x < n → x ∈ D)
    (b : ℤ) (wide : ∀ x : C, 2 * (wt x.val : ℤ) ≤ n+b) :
    (∑ x : C, ((F C x)^2 + b * F C x)) ≤
    (∑ x : D, ((F D x)^2 + b * F D x)) := by
  let i := Submodule.inclusion h
  let g (x : C) := (F C x)^2 + b * F C x
  let T := univ.image i
  have bound : (∑ x, g x) ≤ (∑ x ∈ T, g x) := by
    apply sum_le_sum_of_subset_of_nonpos (subset_univ T)
    intro x _ ne
    have miss : x.val ∉ D := by
      intro hx
      exact ne (mem_image.mpr ⟨⟨x.val,hx⟩,mem_univ _,rfl⟩)
    have hi : F C x ≤ 0 := by
      have : ¬2 * wt x.val < n := fun k => miss (contains x.val x.property k)
      rw [F_eq]
      omega
    have lo : 0 ≤ b + F C x := by rw [F_eq]; linarith only [wide x]
    unfold g
    linarith only [mul_nonpos_of_nonpos_of_nonneg hi lo]
  unfold T at bound
  rw [sum_image (Submodule.inclusion_injective h).injOn] at bound
  exact bound

private theorem squares_bound [Fintype D] (a : ℤ)
    (bound : ∀ x : D, x ≠ 0 → ((n:ℤ) - 2 * wt x.val)^2 ≤ a) :
    (∑ x : D, (F D x)^2) ≤ (2:ℤ)^Module.finrank (ZMod 2) D * a + n^2 - a := by
  have point (x : D) (_ : x ∈ univ) :
      (F D x)^2 ≤ a + if x = 0 then (n:ℤ)^2 - a else 0 := by
    rw [F_eq]
    by_cases hx : x = 0
    · subst x
      simp [wt]
    rw [ite_eq_right hx, add_zero]
    exact bound x hx
  have e := sum_le_sum point
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    sum_ite_eq',ite_eq_left (mem_univ _)] at e
  linarith only [e]

/-- A subcode containing all words strictly below half the length controls
the second moment of the parent through a signed first-moment correction. -/
theorem subgroup_moment (h : D ≤ C) (contains : ∀ x ∈ C, 2 * wt x < n → x ∈ D)
    (a b : ℤ) (wide : ∀ x : C, 2 * (wt x.val : ℤ) ≤ n+b)
    (bound : ∀ x : D, x ≠ 0 → ((n:ℤ) - 2 * wt x.val)^2 ≤ a) :
    (2:ℤ)^Module.finrank (ZMod 2) C * (orderedCount C 0 + b * mult C 0) ≤
      (2:ℤ)^Module.finrank (ZMod 2) D * (a + b * mult D 0) + n^2 - a := by
  let : Fintype C := Fintype.ofFinite _
  let : Fintype D := Fintype.ofFinite _
  have e := outside_bound C D h contains b wide
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,(moments_zero C).2,
    (moments_zero C).1,(moments_zero D).1] at e
  linarith only [e, squares_bound D a bound]

end
end ThreeWeight.General.LowDual
