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
set_option maxHeartbeats 2500000
variable (C : Code) (u : Label C)

def mult : ℤ := ∑ i, if col C i = u then (1:ℤ) else 0
def hits (i j k : Position) : ℤ := if col C i + col C j + col C k = u then 1 else 0
def ordered := ∑ i, ∑ j, ∑ k, hits C u i j k
def strict (i j k : Position) : ℤ :=
  if i<j ∧ j<k ∧ col C i ≠ u ∧ col C j ≠ u ∧ col C k ≠ u then hits C u i j k else 0
def triples := ∑ i, ∑ j, ∑ k, strict C u i j k

private theorem twice (a : Label C) : a+a=0 := by
  apply AddMonoidHom.ext
  intro x
  exact (by decide : ∀ b : ZMod 2, b+b=0) (a x)

private theorem cancel (a b : Label C) : a+b=0 ↔ a=b := by
  rw [← twice C b]
  -- both sides of the replacement have the same final summand
  exact add_right_cancel_iff

theorem translation_ordered (dim : Module.finrank (ZMod 2) C = 8) (hw : AllowedWeights C) :
    ordered C u = 420 + 64*mult C u := by
  let : Fintype C := Fintype.ofFinite C
  have size : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),dim,ZMod.card]
    decide
  have ort (a : Label C) :
      (∑ x : C, sign (a x) * sign (u x)) = 256 * (if a=u then (1:ℤ) else 0) := by
    simp only [← sign_add,← AddMonoidHom.add_apply]
    rw [char,size,cancel]
    split <;> norm_num
  have one : (∑ x : C, signedWeight x.val * sign (u x)) = 256*mult C u := by
    unfold signedWeight mult
    simp only [sum_mul]
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun i _ => ort (col C i)
  have all : (∑ x : C, signedWeight x.val ^ 3 * sign (u x)) = 256*ordered C u := by
    have row (x : C) : signedWeight x.val ^ 3 * sign (u x) =
        ∑ i, ∑ j, ∑ k, sign (x.val i)*sign (x.val j)*sign (x.val k)*sign (u x) := by
      simp only [← sum_mul,← mul_sum,signedWeight]
      ring
    simp_rw [row]
    unfold ordered
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro k _
    have h := ort (col C i + col C j + col C k)
    simp only [AddMonoidHom.add_apply,sign_add] at h
    exact h
  have eq (x : C) : signedWeight x.val ^ 3 * sign (u x) =
      64 * (signedWeight x.val * sign (u x)) + if x=0 then 107520 else 0 := by
    by_cases z : x=0
    · subst x; simp [signed_eq,weight,sign]
    rw [ite_eq_right z,signed_eq]
    rcases hw x z with h|h|h <;> rw [h] <;> norm_num <;> ring
  simp_rw [eq] at all
  rw [sum_add_distrib,← mul_sum,one] at all
  simp at all
  omega

private theorem pairsTotal :
    (∑ i, ∑ j, if col C i = col C j then (1:ℤ) else 0) = 48 + 2 * count C 0 := by
  let b (i j : Position) : ℤ := if i < j ∧ col C i = col C j then 1 else 0
  have r (i j : Position) : (if col C i = col C j then (1:ℤ) else 0) =
      (if i=j then 1 else 0) + b i j + b j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [b,h,h.ne,not_lt.mpr h.le]
    · subst j; simp [b]
    · simp [b,h,h.ne',not_lt.mpr h.le,eq_comm]
  have rev : (∑ i, ∑ j, b j i) = ∑ i, ∑ j, b i j := sum_comm
  have a : count C 0 = ∑ i, ∑ j, b i j := by simp [count,cancel,b]
  simp_rw [r]
  simp only [sum_add_distrib,rev,a]
  simp [Position,two_mul,add_assoc]
end
end ThreeWeight.PairEnergy
