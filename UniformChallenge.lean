module
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

/- Frozen comparison side only. No solution module imports this file. -/
@[expose] public section
namespace ThreeWeight
open scoped Classical
abbrev Position := Fin 48
abbrev Word := Position → ZMod 2
abbrev Code := Submodule (ZMod 2) Word

def weight (x : Word) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card
def FullSupport (C : Code) : Prop := ∀ i : Position, ∃ x : C, x.val i ≠ 0
def AllowedWeights (C : Code) : Prop :=
  ∀ x : C, x ≠ 0 → weight x.val = 20 ∨ weight x.val = 24 ∨ weight x.val = 28
def Preserves (C : Code) (p : Equiv.Perm Position) : Prop :=
  ∀ x : C, (fun i => x.val (p i)) ∈ C
def HasUniformCycles (C : Code) : Prop :=
  ∃ (p : Equiv.Perm Position) (m : ℕ), Preserves C p ∧ 1 < m ∧
    ∀ i, Function.minimalPeriod p i = m
def SymmetricCode (C : Code) : Prop := FullSupport C ∧ AllowedWeights C ∧ HasUniformCycles C
def Projective (C : Code) : Prop :=
  FullSupport C ∧ ∀ i j : Position, i ≠ j → ∃ x : C, x.val i ≠ x.val j
def RealizesThree (C : Code) : Prop :=
  ∀ w : ℕ, w = 20 ∨ w = 24 ∨ w = 28 → ∃ x : C, weight x.val = w
def SelfComplementaryCubic (C : Code) : Prop :=
  (1 : Word) ∈ C ∧ (∀ x ∈ C, x ≠ 0 → 20 ≤ weight x ∧ 4 ∣ weight x) ∧
    ∃ p : Equiv.Perm Position, Preserves C p ∧ (∀ i, p (p (p i)) = i) ∧ (∀ i, p i ≠ i)

theorem maximum_including_zero_columns :
    IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ HasUniformCycles C ∧
      Module.finrank (ZMod 2) C = k} 8 := by sorry
theorem maximum_dimension_eight :
    IsGreatest {k : ℕ | ∃ C : Code, SymmetricCode C ∧ Module.finrank (ZMod 2) C = k} 8 := by sorry
theorem projective_maximum_dimension_eight :
    IsGreatest {k : ℕ | ∃ C : Code, SymmetricCode C ∧ Projective C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 := by sorry
theorem self_complementary_maximum_nine :
    IsGreatest {k : ℕ | ∃ C : Code, SelfComplementaryCubic C ∧
      Module.finrank (ZMod 2) C = k} 9 := by sorry
theorem three_cycles_excluded (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hw : AllowedWeights C) (p : Equiv.Perm Position) (hp : Preserves C p)
    (cube : ∀ i, p (p (p i)) = i) (free : ∀ i, p i ≠ i) : False := by sorry
theorem dimension_at_most_eight (C : Code) (h : SymmetricCode C) :
    Module.finrank (ZMod 2) C ≤ 8 := by sorry
theorem upper_with_zero_columns (C : Code) (hw : AllowedWeights C) (h : HasUniformCycles C) :
    Module.finrank (ZMod 2) C ≤ 8 := by sorry
theorem Example8.example_exists : ∃ (C : Code) (p : Equiv.Perm Position),
    Module.finrank (ZMod 2) C = 8 ∧ FullSupport C ∧ AllowedWeights C ∧
    Preserves C p ∧ (∀ i, p (p (p i)) = i) ∧ (∀ i, p i ≠ i) := by sorry
end ThreeWeight
