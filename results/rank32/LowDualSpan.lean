module
public import LowDualDefs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Separation by a linear form over the two-element field. -/
@[expose] public section
namespace ThreeWeight.General.LowDual
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {n : ℕ} (C : Space n)

theorem span_low (h : ∀ f : Form C, (∀ x ∈ low C, f x = 0) → f = 0) :
    Submodule.span (ZMod 2) (low C) = ⊤ := by
  by_contra k
  obtain ⟨f,ne,sub⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr k)
  exact ne (h f (fun _ hx => sub (Submodule.subset_span hx)))

theorem span_low_iff :
    Submodule.span (ZMod 2) (low C) = ⊤ ↔
      ∀ f : Form C, (∀ x ∈ low C, f x = 0) → f = 0 := by
  refine ⟨fun e f a => ?_,span_low C⟩
  have h : Submodule.span (ZMod 2) (low C) ≤ f.ker := Submodule.span_le.mpr a
  rw [e] at h
  exact LinearMap.ext (fun x => h (Submodule.mem_top : x ∈ (⊤ : Submodule (ZMod 2) C)))

theorem span_low_of_nonzero
    (h : ∀ f : Form C, f ≠ 0 → ¬ ∀ x ∈ low C, f x = 0) :
    Submodule.span (ZMod 2) (low C) = ⊤ :=
  span_low C fun f k => Classical.byContradiction fun ne => h f ne k

end
end ThreeWeight.General.LowDual
