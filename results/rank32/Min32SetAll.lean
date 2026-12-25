module
public import Min32SetCover
public import Min32SetHole

/-! All ranks of the span of words of weight twelve in any subcode of each of the four parents. -/
@[expose] public section
namespace ThreeWeight.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-- Complete attainable sets, with the unique internal hole at k=5 and r=1
for both parents having a zero coordinate. No prior condition on k,r is needed. -/
theorem complete_spectrum (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10)
    (k r : ℕ) :
    HasRanks C k r ↔
      k ≤ 10 ∧ r ≤ k ∧ (k = 5 → zeros C = 1 → r ≠ 1) ∧
      (k = 6 → 4 + zeros C ≤ r) ∧ (k = 7 → 6 + zeros C ≤ r) ∧
      (8 ≤ k → r = k) := by
  constructor
  · rintro ⟨D,h,rfl,rfl⟩
    have z := zeros_le_one C hw hk
    refine ⟨(Submodule.finrank_mono h).trans hk.le, ?_, ?_, ?_, ?_, ?_⟩
    · exact Submodule.finrank_mono (show Submodule.span B {w | w ∈ D ∧ wt w = 12} ≤ D from
        Submodule.span_le.mpr fun _ hx => hx.1)
    · intro h5 h1
      exact five_hole D (allowed_sub h hw) (mult_zero h (by omega)) h5
    · intro h6
      by_cases e : zeros C = 0
      · rw [e,add_zero]
        exact six_floor C D hw h h6
      · have := padded_floor C D hw (by omega) h h6
        omega
    · intro h7
      by_cases e : zeros C = 0
      · rw [e,add_zero]
        exact seven_floor C D hw h h7
      · rw [rank_at D (sufficient C hw hk D h (by omega))]
        omega
    · intro h8
      exact rank_at D (sufficient C hw hk D h (by omega))
  · rintro ⟨a,b,c,d,e,f⟩
    exact attain C hw hk k r a b c d e f


end
end ThreeWeight.General.Min32
