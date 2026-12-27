module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
open Finset
open scoped Classical
namespace ThreeWeight.General.IntegralWalsh

abbrev Form (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] := V →ₗ[ZMod 2] ZMod 2

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

noncomputable section
@[instance_reducible] def allForms : Fintype (Form V) :=
  Fintype.ofInjective (fun a : Form V => (a : V → ZMod 2))
    (fun _ _ h => LinearMap.ext (fun v => congrFun h v))
end
end ThreeWeight.General.IntegralWalsh
