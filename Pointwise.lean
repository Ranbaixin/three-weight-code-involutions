module
public import Energy
import all Energy
import all Moments
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ThreeWeight.PairEnergy
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable (C : Code) (l : Label C)

theorem pointwise (dim : Module.finrank (ZMod 2) C = 8) (hw : AllowedWeights C) (ne : l ≠ 0) :
    count C 0 - 8 ≤ count C l ∧ count C l + count C 0 ≤ 16 := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have size : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),dim,ZMod.card]
    decide
  let d (x : C) : ℤ := if weight x.val = 24 then 32 else 0
  let y (x : C) : ℤ := d x * sign (l x)
  have row (x : C) : wave C x * sign (l x) =
      8 * sign (l x) - y x + if x = 0 then 1120 else 0 := by
    have e := square C x
    rw [signed_eq] at e
    by_cases h : x = 0
    · subst x; simp [weight] at e; simp [y,d,sign,weight]; omega
    rw [ite_eq_right h]
    unfold y d
    rcases hw x h with w|w|w <;> norm_num [w] at e ⊢ <;> unfold sign <;> split <;> omega
  have av := transform C l
  simp_rw [row] at av
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,char,ite_eq_right ne] at av
  simp [size] at av
  have le : ∑ x, y x ≤ ∑ x, d x := by
    apply sum_le_sum
    intro x _
    unfold y d sign
    split_ifs <;> norm_num
  have ge : ∑ x, -d x ≤ ∑ x, y x := by
    apply sum_le_sum
    intro x _
    unfold y d sign
    split_ifs <;> norm_num
  rw [sum_neg_distrib] at ge
  have total : ∑ x, d x = (99 - 8 * count C 0) * 32 := by
    have eq := central C size hw
    simp [d,sum_ite]
    omega
  omega
end
end ThreeWeight.PairEnergy
