module
public import Hyper32Counts
public import Hyper32MassLabels
public import Hyper32MassJoint
public import Hyper32MassAll
import Mathlib.Tactic.FinCases

/-! Read spectrum, group and extension counts off one four-point statistic. -/
@[expose] public section
namespace ThreeWeight.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32

open Hit32 (transversals)
open Group32 (order)

def light : Fin 9 → ℕ := ![246,310,246,310,240,256,240,256,240]
def middle : Fin 9 → ℕ := ![527,527,527,527,542,510,542,510,542]
def heavy : Fin 9 → ℕ := ![250,186,250,186,240,256,240,256,240]

theorem count_congr {C E : Space 32} (h : Equivalent C E) (t : ℕ) :
    countAt C t = countAt E t := by
  obtain ⟨p,hp⟩ := h
  let f : C ≃ E := {
    toFun x := ⟨pull p x.val,(hp _).mp x.property⟩
    invFun y := ⟨(pull p).symm y.val,(hp _).mpr (by
      change pull p ((pull p).symm y.val) ∈ E
      rw [LinearEquiv.apply_symm_apply]
      exact y.property)⟩
    left_inv x := Subtype.ext ((pull p).symm_apply_apply x.val)
    right_inv y := Subtype.ext ((pull p).apply_symm_apply y.val) }
  let : Fintype C := Fintype.ofFinite _
  let : Fintype E := Fintype.ofFinite _
  have sum := Equiv.sum_comp f (fun y : E => if wt y.val = t then (1 : ℕ) else 0)
  rw [countAt,countAt,card_filter,card_filter,← sum]
  exact Finset.sum_congr rfl fun x _ => by
    change (if wt x.val = t then 1 else 0) =
      (if wt (pull p x.val) = t then 1 else 0)
    rw [pull_weight]

theorem listed (i : Fin 9) :
    countAt (nine i) 12 = light i ∧ countAt (nine i) 16 = middle i ∧
      countAt (nine i) 20 = heavy i := by
  have small (j : Fin 4) (a b : ℕ) (h : j.val % 2 = 0 ∧ a = 246 ∧ b = 250 ∨
      j.val % 2 = 1 ∧ a = 310 ∧ b = 186) :
      countAt (rep j) 12 = a ∧ countAt (rep j) 16 = 527 ∧ countAt (rep j) 20 = b := by
    have z := (rep_spec j).2.2.2
    rcases Sharp32.spectrum (rep j) (rep_spec j).2.1 (rep_spec j).2.2.1 with g|g <;>
      unfold Realizes at g <;> omega
  fin_cases i
  · exact small 0 246 250 (by decide)
  · exact small 1 310 186 (by decide)
  · exact small 2 246 250 (by decide)
  · exact small 3 310 186 (by decide)
  · exact Sample0.profile.2.2
  · exact Sample1.profile.2.2
  · exact Sample2.profile.2.2
  · exact Sample3.profile.2.2
  · exact Sample4.profile.2.2

theorem catalogue (C : Space 32) (hc : Eligible C) :
    ∃! i : Fin 9, transversals C = score i ∧
      countAt C 12 = light i ∧ countAt C 16 = middle i ∧ countAt C 20 = heavy i ∧
      order C = sizes i ∧ parentCount C = degrees i ∧
      Nat.card {s : W ⧸ C // ∃ y : W, C.mkQ y = s ∧ layer C y 12} = degrees i ∧
      Nat.card {y : W // layer C y 12} = degrees i * 1024 := by
  obtain ⟨i,hi⟩ := nine_exists C hc
  have t := (classified C hc i).mp hi
  refine ⟨i,⟨t,?_,?_,?_,read_row C hc i t⟩,
    fun j h => score_injective (h.1.symm.trans t)⟩
  · exact (count_congr hi 12).trans (listed i).1
  · exact (count_congr hi 16).trans (listed i).2.1
  · exact (count_congr hi 20).trans (listed i).2.2

theorem labelled :
    Nat.card {C : Space 32 // Eligible C} * 4960 = 3567 * Nat.factorial 32 ∧
    Nat.card {C : Space 32 // Eligible C ∧ parentCount C = 1} * 4960 = 3040 * Nat.factorial 32 ∧
    Nat.card {C : Space 32 // Eligible C ∧ parentCount C = 2} * 4960 = 527 * Nat.factorial 32 :=
  labelled_counts Eligible nine (fun i => valid (slot i)) nine_unique nine_exists entry
    (fun _ => Iff.rfl)

end
end ThreeWeight.General.Hyper32
