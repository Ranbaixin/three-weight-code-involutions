module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Notation

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-! Binary linear codes in their coordinate space, with coordinate actions by pullback. -/

@[expose] public section
namespace ThreeWeight.Bias

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G]

def diff (g : G → ℤ) (u x : G) := g x * g (x+u)
def IsSign (g : G → ℤ) := ∀ x, g x = 1 ∨ g x = -1

/-- Every derivative is a character times a constant. -/
def IsQuad (g : G → ℤ) : Prop :=
  ∀ u, ∃ χ : G → ℤ, IsSign χ ∧ (∀ x y, χ (x+y) = χ x * χ y) ∧
    ∀ x, diff g u x = diff g u 0 * χ x


end ThreeWeight.Bias
namespace ThreeWeight.Unrestricted
abbrev V := Fin 9 → ZMod 2
abbrev Change := V ≃ₗ[ZMod 2] V
def number (x : V) : ℕ :=
  (x 0).val + 2*(x 1).val + 4*(x 2).val + 8*(x 3).val + 16*(x 4).val +
  32*(x 5).val + 64*(x 6).val + 128*(x 7).val + 256*(x 8).val

def polynomials : Fin 8 → List ℕ :=
  ![[3,5,10,12,17,20,21,34,40,42,48,64,65,66,67,128,132,136,140,256,272,288,304],
    [0,33,37,74,288,290,400], [0,5,37,74,290,400], [0,37,74,144,290,400],
    [0,7,32,33,34,81,137,160,162,256,257,260,264,268,289], [0,13,26,193,273,292],
    [0,13,26,193,257,273,288,292], [0,4,5,13,26,36,193,260,273,292]]

def evaluate (n : ℕ) : List ℕ → ℤ
  | [] => 1
  | m :: ms => if n &&& m = m then -evaluate n ms else evaluate n ms

def representative (i : Fin 8) (x : V) := evaluate (number x) (polynomials i)

end ThreeWeight.Unrestricted

namespace ThreeWeight.Unrestricted.Four
open Bias Finset

def catalog : Finset (Fin 8) := {0,1,4,5}
def admissible (g : V → ℤ) : Prop :=
  IsSign g ∧ (∀ u, IsQuad (diff g u)) ∧ ∑ x, g x = -184
def represents (g : V → ℤ) (i : Fin 8) : Prop :=
  ∃ (e : Unrestricted.Change) (a : V), ∀ x, g (e (x+a))=representative i x
theorem exact_classification :
    catalog.card=4 ∧
    (∀ i ∈ catalog, admissible (representative i)) ∧
    ∀ g : V → ℤ, admissible g → ∃! i, i ∈ catalog ∧ represents g i := by sorry

end ThreeWeight.Unrestricted.Four
