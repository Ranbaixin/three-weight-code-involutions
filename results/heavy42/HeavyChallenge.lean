module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Pi

/-! Independent declarations for the joint spectrum. A message is encoded by evaluating the 42
linear forms. Zero and repeated forms are both permitted. -/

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

namespace HeavySpectrum
open FlatMoments

theorem spectrum (k t h : ℕ) (ht : 0 < t) (hh : 32 ≤ h) :
    (∃ i : Fin 42 → ((Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ weight i x) ∧ (∃ u, weight i u = h) ∧ count i 28 = t) ↔
    (h = 32 ∧ 1 ≤ t ∧ t ≤ 4 ∧ t + 1 ≤ k ∧ k ≤ 6) ∨
    ((h = 33 ∨ h = 34) ∧ t = 1 ∧ 2 ≤ k ∧ k ≤ 5) ∨
    (h = 35 ∧ t = 1 ∧ 2 ≤ k ∧ k ≤ 4) ∨
    (h = 36 ∧ t = 1 ∧ 2 ≤ k ∧ k ≤ 6) := by sorry

theorem projected (k t : ℕ) (ht : 0 < t) :
    (∃ i : Fin 42 → ((Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ weight i x) ∧ (∃ u, 32 ≤ weight i u) ∧ count i 28 = t) ↔
    t ≤ 4 ∧ t + 1 ≤ k ∧ k ≤ 6 := by sorry

theorem unique {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (ht : 0 < count i 28) (u v : V) (hu : 32 ≤ weight i u) (hv : 32 ≤ weight i v) :
    u = v := by sorry

end HeavySpectrum
end
