module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Pi

/-! Coordinate forms are arbitrary, including repeated and zero forms.
The minimum-distance hypothesis forces injectivity. -/
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace FlatMoments
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
def weight (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (v : V) : ℕ :=
  (univ.filter fun j => i j v ≠ 0).card

variable [Fintype V]
def count (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (n : ℕ) : ℕ :=
  (univ.filter fun v => weight i v = n).card
end FlatMoments

namespace FlatGap
open FlatMoments

theorem high_weight_four {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
    (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x) (u : V) (hu : 32 ≤ weight i u) :
    count i 28 ≤ 4 := by sorry

theorem four_attained :
    ∃ i : Fin 42 → ((Fin 5 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ weight i x) ∧ (∃ u, weight i u = 32) ∧ count i 28 = 4 := by sorry

theorem four_attained_six :
    ∃ i : Fin 42 → ((Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ weight i x) ∧ (∃ u, weight i u = 32) ∧ count i 28 = 4 := by sorry

theorem rigidity {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
    (hd : Fintype.card V = 64) (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (ht : 6 ≤ count i 28) :
    (∀ j, i j ≠ 0) ∧ count i 20 = 49 ∧ count i 24 = 7 ∧ count i 28 = 7 ∧
    (∀ x, x ≠ 0 → weight i x = 20 ∨ weight i x = 24 ∨ weight i x = 28) := by sorry

theorem distance_spectrum (t : ℕ) :
    (∃ i : Fin 42 → ((Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ weight i x) ∧ count i 28 = t) ↔ t ≤ 5 ∨ t = 7 := by sorry

end FlatGap
end
