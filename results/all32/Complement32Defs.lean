module
public import Distribution32
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

/-! Actual complements of the all-ones line in a binary length-32 code. -/
@[expose] public section
namespace ThreeWeight.General.Sharp32
noncomputable section

def ones : Fin 32 → ZMod 2 := fun _ => 1

def line : Space 32 := Submodule.span (ZMod 2) {ones}

def extension (C : Space 32) : Space 32 := C ⊔ line

/-- The sum equality in particular implies that E lies in D. -/
def IsComplement (D E : Space 32) : Prop :=
  Disjoint E line ∧ extension E = D

/-- The all-ones word belongs to D. Apart from zero and this word,
only the three indicated weights may occur. -/
def ExtendedAllowed (D : Space 32) : Prop :=
  ones ∈ D ∧ ∀ x : D, x ≠ 0 → x.val ≠ ones →
    wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20

/-- Count subspaces inside a fixed D, without taking a quotient by permutations. -/
def ComplementCounts (D : Space 32) : Prop :=
  (∀ E : Space 32, IsComplement D E → Allowed E ∧ Module.finrank (ZMod 2) E = 10) ∧
  Nat.card {E : Space 32 // IsComplement D E} = 1024 ∧
  Nat.card {E : Space 32 // IsComplement D E ∧ zeros E = 1} = 32 ∧
  Nat.card {E : Space 32 // IsComplement D E ∧ zeros E = 0} = 992

def ExtendedSpectrum (D : Space 32) : Prop :=
  countAt D 0 = 1 ∧ countAt D 12 = 496 ∧ countAt D 16 = 1054 ∧
    countAt D 20 = 496 ∧ countAt D 32 = 1

def twist (C : Space 32) (f : C →ₗ[ZMod 2] ZMod 2) :
    C →ₗ[ZMod 2] (Fin 32 → ZMod 2) where
  toFun x := x.val + f x • ones
  map_add' x y := by
    change x.val + y.val + f (x+y) • ones =
      x.val + f x • ones + (y.val + f y • ones)
    rw [map_add, add_smul]
    abel
  map_smul' a x := by
    change a • x.val + f (a • x) • ones = a • (x.val + f x • ones)
    rw [map_smul, smul_add, smul_assoc]

def graph (C : Space 32) (f : C →ₗ[ZMod 2] ZMod 2) : Space 32 :=
  (twist C f).range

def coordinate (C : Space 32) (i : Fin 32) : C →ₗ[ZMod 2] ZMod 2 where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end ThreeWeight.General.Sharp32
