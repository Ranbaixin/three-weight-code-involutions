module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Integer Walsh coefficients on a subspace, tested using forms of
the ambient vector space. -/
@[expose] public section
namespace ThreeWeight.General.IntegralWalsh
open scoped Classical
noncomputable section

abbrev Form (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] := V →ₗ[ZMod 2] ZMod 2

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

def twist (d : V → ℤ) (a : Form V) (v : V) : ℤ :=
  if a v = 0 then d v else -d v

def coeff (d : V → ℤ) (U : Submodule (ZMod 2) V) (a : Form V) : ℤ :=
  ∑ v : V, if v ∈ U then twist d a v else 0

def Local (d : V → ℤ) (U : Submodule (ZMod 2) V) (k : ℕ) : Prop :=
  ∀ T : Submodule (ZMod 2) V, T ≤ U → Module.finrank (ZMod 2) T ≤ k →
    ∀ a : Form V, 0 ≤ coeff d T a

end
end ThreeWeight.General.IntegralWalsh
