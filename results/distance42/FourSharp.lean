module

public import FlatMoments
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Pi

/-! A five-dimensional example with minimum distance 20.
Columns (1,v) have multiplicity wt(v). Columns (0,v) for wt(v) at least
three have multiplicity two. Here v ranges over four-bit words. -/

@[expose] public section
namespace FlatGap
open FlatMoments
namespace FourExample
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
abbrev M := Fin 5 → ZMod 2

def columns : Fin 42 → M :=
  ![![1,1,0,0,0], ![1,0,1,0,0], ![1,1,1,0,0], ![1,1,1,0,0],
    ![1,0,0,1,0], ![1,1,0,1,0], ![1,1,0,1,0], ![1,0,1,1,0],
    ![1,0,1,1,0], ![1,1,1,1,0], ![1,1,1,1,0], ![1,1,1,1,0],
    ![1,0,0,0,1], ![1,1,0,0,1], ![1,1,0,0,1], ![1,0,1,0,1],
    ![1,0,1,0,1], ![1,1,1,0,1], ![1,1,1,0,1], ![1,1,1,0,1],
    ![1,0,0,1,1], ![1,0,0,1,1], ![1,1,0,1,1], ![1,1,0,1,1],
    ![1,1,0,1,1], ![1,0,1,1,1], ![1,0,1,1,1], ![1,0,1,1,1],
    ![1,1,1,1,1], ![1,1,1,1,1], ![1,1,1,1,1], ![1,1,1,1,1],
    ![0,1,1,1,1], ![0,1,1,1,1], ![0,0,1,1,1], ![0,0,1,1,1],
    ![0,1,0,1,1], ![0,1,0,1,1], ![0,1,1,0,1], ![0,1,1,0,1],
    ![0,1,1,1,0], ![0,1,1,1,0]]

def entry (a : M) : M →ₗ[ZMod 2] ZMod 2 where
  toFun x := x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3 + x 4 * a 4
  map_add' x y := by
    simp only [Pi.add_apply, add_mul]
    ac_rfl
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc]

def code (j : Fin 42) := entry (columns j)

theorem distance : ∀ x : M, x ≠ 0 → 20 ≤ weight code x := by decide +kernel

theorem heavy : weight code ![1,0,0,0,0] = 32 := by decide +kernel

theorem four : count code 28 = 4 := by decide +kernel

end FourExample

theorem four_attained :
    ∃ i : Fin 42 → ((Fin 5 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ weight i x) ∧ (∃ u, weight i u = 32) ∧ count i 28 = 4 :=
  ⟨FourExample.code, FourExample.distance, ⟨_, FourExample.heavy⟩, FourExample.four⟩

end FlatGap
