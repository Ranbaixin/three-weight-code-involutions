module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Pi

/-! A separate reduction of two three-weight existence questions to ordinary
code-distance upper bounds. The upper bounds are explicit premises. -/

@[expose] public section
namespace AdjoinOnes
open Finset Submodule
open scoped Pointwise

abbrev Word (n : ℕ) := Fin n → ZMod 2
abbrev Code (n : ℕ) := Submodule (ZMod 2) (Word n)
def wt {n : ℕ} (x : Word n) := (univ.filter fun i => x i ≠ 0).card

variable {n d q : ℕ}



def Interval (d q : ℕ) (C : Code n) : Prop :=
  ∀ x ∈ C, x ≠ 0 → d ≤ wt x ∧ wt x + d ≤ n ∧ q ∣ wt x

def Complementary (d q : ℕ) (D : Code n) : Prop :=
  (1 : Word n) ∈ D ∧ ∀ x ∈ D, x ≠ 0 → d ≤ wt x ∧ q ∣ wt x

theorem dimension_iff (hn : 0 < n) (hd : 0 < d) (le : d ≤ n) (div : q ∣ n) (k : ℕ) :
    (∃ C : Code n, Interval d q C ∧ Module.finrank (ZMod 2) C = k) ↔
    (∃ D : Code n, Complementary d q D ∧ Module.finrank (ZMod 2) D = k+1) := by sorry

theorem maximum_transfer (hn : 0 < n) (hd : 0 < d) (le : d ≤ n) (div : q ∣ n)
    (m : ℕ) (h : IsGreatest {k : ℕ | ∃ C : Code n, Interval d q C ∧
      Module.finrank (ZMod 2) C = k} m) :
    IsGreatest {k : ℕ | ∃ D : Code n, Complementary d q D ∧
      Module.finrank (ZMod 2) D = k} (m+1) := by sorry

end AdjoinOnes
