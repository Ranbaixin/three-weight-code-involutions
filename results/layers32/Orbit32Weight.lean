module
public import Orbit32Span
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A verified ten-row encoder gives the dimension and weight hypotheses
for the eleven-row parent. -/
@[expose] public section
namespace ThreeWeight.General.Sharp32.Orbit32
noncomputable section

def bit (x : B) : ℕ := if x ≠ 0 then 1 else 0

def countBits : (n : ℕ) → (Fin n → B) → ℕ
  | 0, _ => 0
  | n+1, w => bit (w 0) + countBits n (fun r => w r.succ)

theorem countBits_eq (n : ℕ) (w : Fin n → B) :
    wt w = countBits n w := by
  induction n with
  | zero => simp [wt, countBits]
  | succ n ih =>
    rw [countBits, ← ih, wt, wt, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    rfl

theorem good_of_encoder (r : Rows) (g : Point →ₗ[B] Output) (h0 : r 0 = ones)
    (hu : ∀ i : Fin 10, g (unitAt i) = r i.succ)
    (hw : ∀ x : Point, x ≠ 0 → wt (g x) = 12 ∨ wt (g x) = 16 ∨ wt (g x) = 20) :
    Good r := by
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra h
    have w := hw x h
    simp [hx,wt] at w
  have ha : Allowed g.range := by
    rintro ⟨_,x,rfl⟩ h
    exact hw x (by intro e; subst x; exact h (Subtype.ext (map_zero _)))
  have dim : Module.finrank B g.range = 10 := by
    rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fin_fun]
  have eq : parent r = extension g.range := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => rw [h0]; exact ones_mem_extension _
      | succ i => exact le_extension _ ⟨unitAt i, hu i⟩
    · refine sup_le ?_ (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (show ones ∈ parent r from h0 ▸ parent_mem r 0)))
      rintro _ ⟨x,rfl⟩
      rw [← expand x, map_sum]
      apply (parent r).sum_mem
      intro i _
      rw [map_smul, hu]
      exact (parent r).smul_mem _ (parent_mem _ _)
  refine ⟨h0, ?_⟩
  rw [eq]
  exact extension_spec _ ha dim

end
end ThreeWeight.General.Sharp32.Orbit32
