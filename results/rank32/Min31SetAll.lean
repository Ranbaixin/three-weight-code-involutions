module
public import Min32SetAll

/-! Exact subcode rank spectrum for any optimal length-31 code. -/
@[expose] public section
namespace ThreeWeight.General.Min31
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

open Pad31

/-- Padding preserves the span of each weight separately. -/
theorem padded_level (D : Space 31) (t : ℕ) :
    Submodule.span B {w | w ∈ pad D ∧ wt w = t} =
      pad (Submodule.span B {w | w ∈ D ∧ wt w = t}) := by
  have map (E : Space 31) : pad E = E.map padWord := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  have image : {w | w ∈ pad D ∧ wt w = t} = padWord '' {w | w ∈ D ∧ wt w = t} := by
    ext y
    constructor
    · rintro ⟨⟨x,rfl⟩,hx⟩
      exact ⟨x.val,⟨x.property,(weight_pad _).symm.trans hx⟩,rfl⟩
    · rintro ⟨x,⟨hx,wx⟩,rfl⟩
      exact ⟨⟨⟨x,hx⟩,rfl⟩,(weight_pad _).trans wx⟩
  rw [map (Submodule.span B {w | w ∈ D ∧ wt w = t}),Submodule.map_span,image]

theorem pad_spectrum (C : Space 31) (k r : ℕ) :
    (∃ D : Space 31, D ≤ C ∧ Module.finrank B D = k ∧
      Module.finrank B (Submodule.span B {w | w ∈ D ∧ wt w = 12}) = r) ↔
    Min32.HasRanks (pad C) k r := by
  have eq (D : Space 31) : Min32.lowRank (pad D) =
      Module.finrank B (Submodule.span B {w | w ∈ D ∧ wt w = 12}) := by
    unfold Min32.lowRank
    rw [padded_level]
    exact finrank_pad _
  constructor
  · rintro ⟨D,h,s,a⟩
    refine ⟨pad D,?_,(finrank_pad D).trans s,(eq D).trans a⟩
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,h x.property⟩,rfl⟩
  · rintro ⟨E,p,q,u⟩
    let D := E.comap padWord
    have h : D ≤ C := by
      intro x hx
      obtain ⟨y,hy⟩ := p (show padWord x ∈ E from hx)
      exact (pad_injective (show padWord y.val = padWord x from hy)) ▸ y.property
    have pd : pad D = E := by
      ext x
      constructor
      · rintro ⟨w,rfl⟩
        exact w.property
      · intro hx
        obtain ⟨y,rfl⟩ := p hx
        exact ⟨⟨y.val,hx⟩,rfl⟩
    rw [← pd] at q u
    exact ⟨D,h,(finrank_pad D).symm.trans q,(eq D).symm.trans u⟩

/-- The distance and dimension hypotheses alone force the exact
attainable ranks for all subcodes of each individual length-31 parent. -/
theorem complete_spectrum31 (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank B C = 10) (k r : ℕ) :
    (∃ D : Space 31, D ≤ C ∧ Module.finrank B D = k ∧
      Module.finrank B (Submodule.span B {w | w ∈ D ∧ wt w = 12}) = r) ↔
      k ≤ 10 ∧ r ≤ k ∧ (k = 5 → r ≠ 1) ∧ (k = 6 → 5 ≤ r) ∧ (7 ≤ k → r = k) := by
  have hw := Base31.forced C hd hk
  rw [pad_spectrum, Min32.complete_spectrum (pad C) ((allowed_pad C).mpr hw)
    ((finrank_pad C).trans hk), (zero_count C hw hk).2]
  omega


end
end ThreeWeight.General.Min31
