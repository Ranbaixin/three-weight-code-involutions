module
public import Proj32Defs
import all Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace ThreeWeight.General.Proj32
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def sgn (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

theorem sgn_add : ∀ a b : ZMod 2, sgn (a + b) = sgn a * sgn b := by decide

def wave (p : Fin 20 → Vec) (u : Vec) : ℤ := ∑ k, sgn (dot u (p k))

def W : Finset Vec := univ.filter fun u => wt (evenRow u) = 4

def allOne : Vec := fun _ => 1

theorem weight_cases : ∀ u : Vec, u = 0 ∨ u = allOne ∨ wt (evenRow u) = 2 ∨
    wt (evenRow u) = 4 := by decide +kernel

theorem W_card : W.card = 15 := by decide +kernel

theorem weight_six : ∀ u : Vec, wt (evenRow u) = 6 ↔ u = allOne := by decide +kernel

theorem wt_zero : wt (evenRow 0) = 0 := by decide +kernel

theorem sgn_sq : ∀ x, sgn x * sgn x = 1 := by decide

theorem dot_add (u x y : Vec) : dot u (x+y) = dot u x + dot u y := by
  simp [dot,mul_add,sum_add_distrib]

theorem wave_eq (p : Fin 20 → Vec) (u : Vec) :
    wave p u = 20 - 2*(wt (fun j => dot u (p j)) : ℤ) := by
  have bit (i : Fin 20) : sgn (dot u (p i)) = 1 - (if dot u (p i) ≠ 0 then 2 else 0 : ℤ) := by
    by_cases h : dot u (p i) = 0 <;> simp [sgn,h]
  simp only [wave, bit, sum_sub_distrib, sum_ite, sum_const_zero, add_zero, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin, wt]
  ring

theorem wave_zero (p : Fin 20 → Vec) : wave p 0 = 20 := by
  simp [wave,dot,sgn]

theorem wave_shift (p : Fin 20 → Vec) (v u : Vec) :
    wave (fun j => p j + v) u = wave p u * sgn (dot u v) := by
  simp [wave, dot_add, sgn_add, sum_mul]

private def pairing (x : Vec) : Vec →+ ZMod 2 where
  toFun u := dot u x
  map_zero' := by simp [dot]
  map_add' _ _ := by simp [dot,add_mul,sum_add_distrib]

theorem vec_card : Fintype.card Vec = 32 := by
  simp [Vec,ZMod.card]

private theorem orth (x y : Vec) :
    ∑ u : Vec, sgn (dot u x) * sgn (dot u y) = if x = y then 32 else 0 := by
  let f := pairing x + pairing y
  have eq : (∀ u, f u = 0) ↔ x = y := by
    have bit : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
    refine ⟨fun h => ?_, fun h u => ?_⟩
    · ext i
      have hi := h (fun j => if j = i then 1 else 0)
      simpa [f,pairing,dot,ite_mul,bit] using hi
    · exact (bit _ _).mpr (congrArg (fun z => dot u z) h)
  have factors (u : Vec) : sgn (dot u x) * sgn (dot u y) = sgn (f u) :=
    (sgn_add _ _).symm
  simp only [factors]
  change (∑ u, sign (f u)) = _
  simp only [orthogonal,eq,vec_card]
  norm_num

theorem inversion (p : Fin 20 → Vec) (x : Vec) :
    ∑ u : Vec, sgn (dot u x) * wave p u = ∑ j, (if x = p j then (32:ℤ) else 0) := by
  simp only [wave,mul_sum]
  rw [sum_comm]
  simp_rw [orth]

theorem at_point (p : Fin 20 → Vec) (hi : Function.Injective p) (j : Fin 20) :
    ∑ u : Vec, sgn (dot u (p j)) * wave p u = 32 := by
  rw [inversion]
  simp [hi.eq_iff]

theorem at_missing (p : Fin 20 → Vec) (x : Vec) (hx : ∀ j, x ≠ p j) :
    ∑ u : Vec, sgn (dot u x) * wave p u = 0 := by
  simp [inversion,hx]

theorem parseval (p : Fin 20 → Vec) (hi : Function.Injective p) :
    ∑ u : Vec, (wave p u)^2 = 640 := by
  simp only [sq]
  conv_lhs =>
    arg 2
    ext u
    lhs
    unfold wave
  simp only [sum_mul]
  rw [sum_comm]
  simp [at_point p hi]

theorem memW (u : Vec) : u ∈ W ↔ wt (evenRow u) = 4 := by simp [W]

theorem wt_allOne : wt (evenRow allOne) = 6 := (weight_six _).mpr rfl

theorem allOne_ne : allOne ≠ 0 := by decide +kernel

/-- Parseval leaves no energy for the sixth-weight character. -/
theorem h6 (p : Fin 20 → Vec) (hi : Function.Injective p)
    (h2 : ∀ u : Vec, wt (evenRow u) = 2 → wt (fun k => dot u (p k)) = 10)
    (h4 : ∀ u : Vec, wt (evenRow u) = 4 →
      wt (fun k => dot u (p k)) = 8 ∨ wt (fun k => dot u (p k)) = 12) :
    ∀ u : Vec, wt (evenRow u) = 6 → wt (fun k => dot u (p k)) = 10 := by
  have parts (u : Vec) : (wave p u)^2 =
      (if u = 0 then 400 else 0) + (if u = allOne then (wave p allOne)^2 else 0) +
      (if u ∈ W then 16 else 0) := by
    simp only [memW]
    rcases weight_cases u with rfl | rfl | hu | hu
    · norm_num [wave_zero,wt_zero,Ne.symm allOne_ne]
    · simp [wt_allOne,allOne_ne]
    · have hn : u ≠ 0 := by rintro rfl; rw [wt_zero] at hu; contradiction
      have ha : u ≠ allOne := by rintro rfl; rw [wt_allOne] at hu; contradiction
      norm_num [wave_eq,h2 u hu,hu,hn,ha]
    · have hn : u ≠ 0 := by rintro rfl; rw [wt_zero] at hu; contradiction
      have ha : u ≠ allOne := by rintro rfl; rw [wt_allOne] at hu; contradiction
      rcases h4 u hu with h|h <;> norm_num [wave_eq,h,hu,hn,ha]
  have H := parseval p hi
  rw [sum_congr rfl (fun u _ => parts u),sum_add_distrib,sum_add_distrib] at H
  have aux : (∑ u : Vec, if u ∈ W then (16:ℤ) else 0) = 240 := by
    rw [← sum_filter]
    simp [W_card]
  rw [aux] at H
  simp at H
  have z : wave p allOne = 0 := by
    have : (wave p allOne)^2 = 0 := by omega
    exact sq_eq_zero_iff.mp this
  rw [wave_eq] at z
  intro u hu
  rw [(weight_six _).mp hu]
  omega

end ThreeWeight.General.Proj32
