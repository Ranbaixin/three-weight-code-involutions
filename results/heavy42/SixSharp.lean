module

public import FlatMoments
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Pi

/-! A six-dimensional extension with a word of weight 32. Deleting
the last generator row gives the columns of FourExample up to ordering.
The extra coset has eight words of weight 24 and 24 of weight 20. -/

@[expose] public section
namespace FlatGap
open FlatMoments
namespace SixExample
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
abbrev M := Fin 6 → ZMod 2

def columns : Fin 42 → M :=
  ![![1,1,0,0,0,0], ![1,1,1,0,0,0], ![1,1,0,1,0,0],
    ![1,0,1,1,0,0], ![0,1,1,1,0,0], ![1,1,1,1,0,0],
    ![1,1,0,0,1,0], ![1,0,1,0,1,0], ![0,1,1,0,1,0],
    ![1,1,1,0,1,0], ![1,0,0,1,1,0], ![0,1,0,1,1,0],
    ![1,1,0,1,1,0], ![0,0,1,1,1,0], ![1,0,1,1,1,0],
    ![1,0,1,1,1,0], ![1,1,1,1,1,0], ![1,1,1,1,1,0],
    ![1,0,1,0,0,1], ![1,1,1,0,0,1], ![1,0,0,1,0,1],
    ![1,1,0,1,0,1], ![1,0,1,1,0,1], ![0,1,1,1,0,1],
    ![1,1,1,1,0,1], ![1,1,1,1,0,1], ![1,0,0,0,1,1],
    ![1,1,0,0,1,1], ![1,0,1,0,1,1], ![0,1,1,0,1,1],
    ![1,1,1,0,1,1], ![1,1,1,0,1,1], ![1,0,0,1,1,1],
    ![0,1,0,1,1,1], ![1,1,0,1,1,1], ![1,1,0,1,1,1],
    ![0,0,1,1,1,1], ![1,0,1,1,1,1], ![0,1,1,1,1,1],
    ![0,1,1,1,1,1], ![1,1,1,1,1,1], ![1,1,1,1,1,1]]

def entry (a : M) : M →ₗ[ZMod 2] ZMod 2 where
  toFun x := x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3 + x 4 * a 4 + x 5 * a 5
  map_add' x y := by
    simp only [Pi.add_apply, add_mul]
    ac_rfl
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc]

def code (j : Fin 42) := entry (columns j)

theorem distance : ∀ x : M, x ≠ 0 → 20 ≤ weight code x := by decide +kernel

theorem heavy : weight code ![1,0,0,0,0,0] = 32 := by decide +kernel

theorem four : count code 28 = 4 := by decide +kernel

end SixExample

theorem four_attained_six :
    ∃ i : Fin 42 → ((Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ weight i x) ∧ (∃ u, weight i u = 32) ∧ count i 28 = 4 :=
  ⟨SixExample.code, SixExample.distance, ⟨_, SixExample.heavy⟩, SixExample.four⟩

end FlatGap
