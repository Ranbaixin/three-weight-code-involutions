module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Pi

/-! Challenge. Frequencies count positions, not labels.
A plane is the fibre of a linear surjection onto six bits.
The other fibres are in bijection with three-flats through it. -/
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace FlatOrth
def wt {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {n : ℕ} (i : Fin n → (V →ₗ[ZMod 2] ZMod 2)) (x : V) : ℕ :=
  (univ.filter fun j => i j x ≠ 0).card
end FlatOrth

namespace FlatPlane
abbrev W := Fin 8 → ZMod 2
abbrev Q := Fin 6 → ZMod 2

def eval8 (a : W) : W →ₗ[ZMod 2] ZMod 2 where
  toFun x := x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3 +
             x 4 * a 4 + x 5 * a 5 + x 6 * a 6 + x 7 * a 7
  map_add' x y := by
    simp only [Pi.add_apply, add_mul]
    ac_rfl
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc]

def mass (q : Fin 48 → Q) (y : Q) : ℕ :=
  (univ.filter fun j => q j = y).card

def HasPlane (c : Fin 48 → W) (t : ℕ) : Prop :=
  ∃ p : W →ₗ[ZMod 2] Q, Function.Surjective p ∧
    ∃ y : Q, mass (p ∘ c) y = 6 ∧ (univ.filter fun z => mass (p ∘ c) z = 2).card = t

open FlatOrth
theorem gap (c : Fin 48 → W)
    (hw : ∀ x : W, x ≠ 0 → wt (fun j => eval8 (c j)) x = 20 ∨
      wt (fun j => eval8 (c j)) x = 24 ∨ wt (fun j => eval8 (c j)) x = 28)
    (t : ℕ) (ht : HasPlane c t) : t ≤ 5 ∨ t = 7 := by sorry

theorem both :
    ∃ c : Fin 48 → W, (∀ j, c j ≠ 0) ∧
      (∀ x : W, x ≠ 0 → wt (fun j => eval8 (c j)) x = 20 ∨
        wt (fun j => eval8 (c j)) x = 24 ∨ wt (fun j => eval8 (c j)) x = 28) ∧
      HasPlane c 7 ∧ HasPlane c 5 := by sorry

theorem spectrum (t : ℕ) :
    (∃ c : Fin 48 → W, (∀ j, c j ≠ 0) ∧
      (∀ x : W, x ≠ 0 → wt (fun j => eval8 (c j)) x = 20 ∨
        wt (fun j => eval8 (c j)) x = 24 ∨ wt (fun j => eval8 (c j)) x = 28) ∧
      HasPlane c t) ↔ t ≤ 5 ∨ t = 7 := by sorry
end FlatPlane

namespace FlatMoments
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
def weight (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (v : V) : ℕ :=
  (univ.filter fun j => i j v ≠ 0).card

def multiplicity (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (a : V →ₗ[ZMod 2] ZMod 2) : ℕ :=
  (univ.filter fun j => i j = a).card

variable [Fintype V]
def count (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (n : ℕ) : ℕ :=
  (univ.filter fun v => weight i v = n).card

def partialCount (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
    (a : V →ₗ[ZMod 2] ZMod 2) (n : ℕ) : ℕ :=
  (univ.filter fun v => weight i v = n ∧ a v = 0).card
end FlatMoments

namespace FlatGap
open FlatMoments
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
    (hv : Fintype.card V = 64) (hn : ∀ j, i j ≠ 0)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28)
include hv hn hw

theorem doubles [Fintype (V →ₗ[ZMod 2] ZMod 2)] :
    (∀ a, FlatMoments.multiplicity i a ≤ 2) ∧
    (univ.filter fun a => FlatMoments.multiplicity i a = 2).card = count i 28 ∧
    (count i 28 ≤ 5 ∨ count i 28 = 7) := by sorry

theorem fano (t : count i 28 = 7) :
    ∃ W : Submodule (ZMod 2) V, Module.finrank (ZMod 2) W = 3 ∧
      ∀ x, weight i x = 24 ↔ x ∈ W ∧ x ≠ 0 := by sorry

theorem all_matched (t : count i 28 = 7) (a : V →ₗ[ZMod 2] ZMod 2)
    (ha : FlatMoments.multiplicity i a = 2) :
    partialCount i a 24 = 3 ∧ partialCount i a 28 = 1 := by sorry
end FlatGap
end
