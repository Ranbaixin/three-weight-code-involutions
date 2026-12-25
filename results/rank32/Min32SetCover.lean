module
public import Min32SetRows0
public import Min32SetRows1
public import Min32SetRows2
public import Min32SetRows3
public import Min32RankAll
import Mathlib.Tactic.FinCases

/-! All five-dimensional seeds and the attainable rank frontier. -/
@[expose] public section
namespace ThreeWeight.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

open Seeds

theorem five_seeds (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10) :
    HasRanks C 5 2 ∧
    (if zeros C = 0 then HasRanks C 5 1 else HasRanks C 5 3) := by
  obtain ⟨j,q⟩ := rep_covers C hw hk
  rw [q.zeros,(rep_spec j).2.2.2]
  fin_cases j
  · exact ⟨realize seedJ0R2 q.symm,realize seedJ0R1 q.symm⟩
  · exact ⟨realize seedJ1R2 q.symm,realize seedJ1R3 q.symm⟩
  · exact ⟨realize seedJ2R2 q.symm,realize seedJ2R1 q.symm⟩
  · exact ⟨realize seedJ3R2 q.symm,realize seedJ3R3 q.symm⟩

/-- Each permitted pair is obtained from a boundary subcode by restriction. -/
theorem attain (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10)
    (k r : ℕ) (ke : k ≤ 10) (re : r ≤ k)
    (five : k = 5 → zeros C = 1 → r ≠ 1) (six : k = 6 → 4 + zeros C ≤ r)
    (seven : k = 7 → 6 + zeros C ≤ r) (eight : 8 ≤ k → r = k) :
    HasRanks C k r := by
  by_cases e : r = k
  · have a : HasRanks C 10 10 := (exact_high C hw hk 10 le_rfl (by omega)).2
    exact descend a k r (by omega) re (by omega)
  by_cases a : r = 0
  · subst r
    exact (exact_small C hw hk k (by omega)).2
  obtain ⟨s,f⟩ := five_seeds C hw hk
  obtain ⟨s₆,s₇,_⟩ := rank_profile C hw hk
  by_cases z : zeros C = 0
  · rw [ite_eq_left z] at f s₆ s₇
    have splits : (r ≤ 6 ∧ k ≤ r + 1) ∨ (r ≤ 4 ∧ k ≤ r + 2) ∨
        (r ≤ 2 ∧ k ≤ r + 3) ∨ (r ≤ 1 ∧ k ≤ r + 4) := by omega
    rcases splits with p|p|p|p
    · exact descend (show HasRanks C 7 6 from s₇.2) k r p.1 re (by omega)
    · exact descend (show HasRanks C 6 4 from s₆.2) k r p.1 re (by omega)
    · exact descend s k r p.1 re (by omega)
    · exact descend f k r p.1 re (by omega)
  · rw [ite_eq_right z] at f s₆
    have := zeros_le_one _ hw hk
    have splits : (r ≤ 5 ∧ k ≤ r + 1) ∨ (r ≤ 3 ∧ k ≤ r + 2) ∨
        (r ≤ 2 ∧ k ≤ r + 3) := by omega
    rcases splits with p|p|p
    · exact descend (show HasRanks C 6 5 from s₆.2) k r p.1 re (by omega)
    · exact descend f k r p.1 re (by omega)
    · exact descend s k r p.1 re (by omega)


end
end ThreeWeight.General.Min32
