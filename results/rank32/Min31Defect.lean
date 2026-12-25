module
public import Min31Exception
public import Pad31Basic
import all Min31Moments
import all Universal
import all Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One missing dimension at most for low-weight words of length 31. -/
@[expose] public section
namespace ThreeWeight.General.LowDual
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

open Pad31

/-- No embedding in a ten-dimensional parent is required.
Any subcode containing all words of weight at most 15 has codimension
at most one when all nonzero weights lie between 12 and 20. -/
theorem light31_codimension (C D : Space 31) (h : D ≤ C)
    (contains : ∀ x ∈ C, x ≠ 0 → wt x < 16 → x ∈ D)
    (window : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val ∧ wt x.val ≤ 20)
    (rank : 6 ≤ Module.finrank (ZMod 2) C) :
    Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) D + 1 := by
  have sub : pad D ≤ pad C := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := (mem_pad D w).mp hw
    exact (mem_pad C w).mpr ⟨h h₁,h₂⟩
  have small (w) (hw : w ∈ pad C) (lo : 2 * wt w < 32) : w ∈ pad D := by
    obtain ⟨x,e⟩ := (padEquiv C).surjective ⟨w,hw⟩
    have eq : padWord x.val = w := congrArg Subtype.val e
    rw [← eq,weight_pad] at lo
    have hx : x.val ∈ D := by
      by_cases z : x.val = 0
      · rw [z]
        exact D.zero_mem
      exact contains x.val x.property z (by omega)
    rw [← eq]
    exact (padEquiv D ⟨x.val,hx⟩).property
  have wide (y : pad C) (hy : y ≠ 0) : 12 ≤ wt y.val ∧ wt y.val ≤ 20 := by
    obtain ⟨x,rfl⟩ := (padEquiv C).surjective y
    rw [padEquiv_val,weight_pad]
    exact window x (fun t => hy (by rw [t,map_zero]))
  have z : 0 < mult (pad C) 0 := by
    have v : coord (pad C) (Fin.last 31) = 0 := LinearMap.ext (zero_last C)
    have card : 0 < (univ.filter fun i => coord (pad C) i = 0).card :=
      card_pos.mpr ⟨Fin.last 31,mem_filter.mpr ⟨mem_univ _,v⟩⟩
    unfold mult
    omega
  by_contra bad
  have key := two_loss_32 (pad C) (pad D) sub small wide
    (by rw [finrank_pad]; exact rank) (by rw [finrank_pad,finrank_pad]; omega)
  exact z.ne' key.2.2

/-- Without a condition on a parent, the entire top half can cost
at most one dimension, even if intermediate weights are allowed. -/
theorem light31_rank (C : Space 31)
    (window : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val ∧ wt x.val ≤ 20)
    (rank : 6 ≤ Module.finrank (ZMod 2) C) :
    Module.finrank (ZMod 2) C ≤
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {x | x ∈ C ∧ wt x < 16}) + 1 := by
  exact light31_codimension C _ (Submodule.span_le.mpr fun _ hx => hx.1)
    (fun _ hx _ lo => Submodule.subset_span ⟨hx,lo⟩) window rank

/-- Weight twelve alone suffices for the same rank estimate in a
three-weight code. Only inclusion of nonzero weights is assumed. -/
theorem twelve31_rank (C : Space 31)
    (spectrum : ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20)
    (rank : 6 ≤ Module.finrank (ZMod 2) C) :
    Module.finrank (ZMod 2) C ≤
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {x | x ∈ C ∧ wt x = 12}) + 1 := by
  apply light31_codimension C _ (Submodule.span_le.mpr fun _ hx => hx.1) _ _ rank
  · intro x hx ne lo
    have eq := spectrum ⟨x,hx⟩ (fun e => ne (congrArg Subtype.val e))
    change wt x = 12 ∨ wt x = 16 ∨ wt x = 20 at eq
    apply Submodule.subset_span
    exact ⟨hx, by omega⟩
  · intro x ne
    have := spectrum x ne
    omega

end
end ThreeWeight.General.LowDual
