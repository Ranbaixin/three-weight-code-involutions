module
public import SimplexSupport
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace ThreeWeight.General.IntegralWalsh
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable {I : Type*} [Fintype I] {g : I → V}

theorem projective_sum (pg : projective g) (a : Form V) :
    (∑ i, spin (a (g i))) + (∑ x ∈ missing g, spin (a x)) + 1 =
      ∑ x, spin (a x) := by
  have e : (0 : V) ∉ univ.image g := by simp [pg.1.2]
  have q := sum_add_sum_compl (insert 0 (univ.image g)) (fun x => spin (a x))
  rw [sum_insert e, sum_image pg.2.injOn, map_zero,spin_zero] at q
  have h : (insert 0 (univ.image g))ᶜ = missing g := rfl
  rw [h] at q
  linarith only [q]

theorem zero_off (small : (missing g).card < Module.finrank (ZMod 2) V) :
    ∃ a : Form V, a ≠ 0 ∧ ∀ x ∈ missing g, a x = 0 := by
  let U := Submodule.span (ZMod 2) (↑(missing g) : Set V)
  have b : Module.finrank (ZMod 2) U ≤ (missing g).card :=
    finrank_span_finset_le_card _
  have q : U < ⊤ := lt_of_le_of_ne le_top (by
    intro h
    rw [h,finrank_top] at b
    omega)
  obtain ⟨a,ha,c⟩ := Submodule.exists_le_ker_of_lt_top U q
  exact ⟨a,ha,fun x hx => c (Submodule.subset_span hx)⟩


end
end ThreeWeight.General.IntegralWalsh
