module
public import Triples
import all Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
namespace ThreeWeight.PairEnergy
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable (C : Code) (u : Label C)
private def total (g : Position → Position → Position → ℤ) := ∑ i, ∑ j, ∑ k, g i j k
private theorem rotate (g : Position → Position → Position → ℤ) :
    total (fun i j k => g j k i) = total g := by
  unfold total
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm
private theorem flip (g : Position → Position → Position → ℤ) :
    total (fun i j k => g j i k) = total g := sum_comm
private def pureHit (i j k : Position) : ℤ :=
  if col C i ≠ u ∧ col C j ≠ u ∧ col C k ≠ u then hits C u i j k else 0

private theorem permutation : total (pureHit C u) = 6 * triples C u := by
  let t := strict C u
  have row (i j k : Position) : pureHit C u i j k =
      t i j k + t j k i + t k i j + t j i k + t k j i + t i k j := by
    have ij : col C j + col C i = col C i + col C j := add_comm _ _
    have jk : col C j + col C k + col C i = col C i + col C j + col C k := by ac_rfl
    have ki : col C k + col C i + col C j = col C i + col C j + col C k := by ac_rfl
    have ik : col C i + col C k + col C j = col C i + col C j + col C k := by ac_rfl
    have kj : col C k + col C j + col C i = col C i + col C j + col C k := by ac_rfl
    simp only [pureHit,t,strict,hits,jk,ki,ik,kj,ij]
    by_cases h : col C i + col C j + col C k = u
    · rw [ite_eq_left h]
      by_cases a : col C i = u
      · simp [a]
      by_cases b : col C j = u
      · simp [b]
      by_cases c : col C k = u
      · simp [c]
      have x : i ≠ j := by rintro rfl; simp [twice] at h; exact c h
      have y : j ≠ k := by rintro rfl; rw [add_assoc,twice,add_zero] at h; exact a h
      have z : i ≠ k := by rintro rfl; rw [← ik,twice,zero_add] at h; exact b h
      simp only [a,b,c,ne_eq,not_false_eq_true,and_true,ite_true]
      rcases lt_or_gt_of_ne x with X|X <;> rcases lt_or_gt_of_ne y with Y|Y <;> rcases lt_or_gt_of_ne z with Z|Z <;>
          simp [X,Y,Z,not_lt.mpr X.le,not_lt.mpr Y.le,not_lt.mpr Z.le] <;> grind
    · simp [h]
  have r1 := rotate t
  have r2 := (rotate (fun i j k => t j k i)).trans r1
  have r3 := flip t
  have r4 := (rotate (fun i j k => t j i k)).trans r3
  have r5 := (rotate (fun i j k => t k j i)).trans r4
  unfold total at *
  simp only [row,sum_add_distrib,r1,r2,r3,r4,r5]
  change _ = 6 * (∑ i, ∑ j, ∑ k, t i j k)
  ring

theorem translation_distinct (dim : Module.finrank (ZMod 2) C = 8) (hw : AllowedWeights C) :
    6 * triples C u = 420 - 80 * mult C u - 6 * mult C u * count C 0 + 2 * mult C u ^ 3 := by
  let v (i : Position) : ℤ := if col C i = u then 1 else 0
  let g (i j k : Position) : ℤ := v i * (if col C j = col C k then 1 else 0)
  have row (i j k) : hits C u i j k = pureHit C u i j k +
      g i j k + g j k i + g k i j - 2 * v i * v j * v k := by
    have eq (x y z : Label C) : x+y=z ↔ x+y+z=0 := (cancel C _ _).symm
    have t : col C i + col C j + col C k = u ↔ col C i + col C j + col C k + u = 0 :=
      eq _ _ _
    simp only [hits,pureHit,g,v,t]
    by_cases a : col C i = u
    · have s : col C i + col C j + col C k + u = col C j + col C k := by
        rw [a]
        calc
          _ = u+u+(col C j+col C k) := by ac_rfl
          _ = _ := by rw [twice,zero_add]
      simp only [s,cancel]
      by_cases b : col C j=u <;> by_cases c : col C k=u <;> simp [a,b,c] ; grind
    by_cases b : col C j = u
    · have s : col C i + col C j + col C k + u = col C k + col C i := by
        rw [b]
        calc
          _ = u+u+(col C k+col C i) := by ac_rfl
          _ = _ := by rw [twice,zero_add]
      simp only [s,cancel]
      by_cases c : col C k=u <;> simp [a,b,c,eq_comm]
    by_cases c : col C k = u
    · simp [a,b,c,add_assoc,twice,cancel]
    simp [a,b,c]
  have r1 := rotate g
  have r2 := (rotate (fun i j k => g j k i)).trans r1
  have p : total g = mult C u * (48 + 2*count C 0) := by
    simp only [total,g,← mul_sum,← sum_mul,pairsTotal,mult,v]
  have m := permutation C u
  have r := translation_ordered C u dim hw
  unfold total at *
  unfold ordered at r
  simp only [row,sum_add_distrib,sum_sub_distrib,r1,r2,p,m] at r
  have j : (∑ i, ∑ j, ∑ k, 2 * v i * v j * v k) = 2 * mult C u ^ 3 := by
    simp only [← mul_sum,← sum_mul,mult,v]; ring
  rw [j] at r
  linarith
end
end ThreeWeight.PairEnergy
