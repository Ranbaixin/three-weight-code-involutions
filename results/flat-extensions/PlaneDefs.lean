module

public import FlatOrth
public import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases

/-! A common full-support eight-dimensional realization of both plane counts.
A plane is a fiber of a surjective linear map from eight to six bits.
Each other fiber of size two, together with the chosen fiber of size six,
determines one three-flat of total mass eight. -/

@[expose] public section
namespace FlatPlane
open Finset FlatOrth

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

def mass (q : Fin 48 → Q) (y : Q) : ℕ := (univ.filter fun j => q j = y).card

def HasPlane (c : Fin 48 → W) (t : ℕ) : Prop :=
  ∃ p : W →ₗ[ZMod 2] Q, Function.Surjective p ∧
    ∃ y : Q, mass (p ∘ c) y = 6 ∧ (univ.filter fun z => mass (p ∘ c) z = 2).card = t


end FlatPlane
