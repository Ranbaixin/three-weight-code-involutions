module
public import FlatMoments
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Pi

/-! The first row has the prescribed heavy weight. Every smaller
dimension uses the initial rows of the displayed matrix. -/

@[expose] public section
namespace HeavySpectrum
open FlatMoments
set_option maxRecDepth 32768
set_option maxHeartbeats 25000000

def Occurs (k t h : ℕ) : Prop :=
  ∃ i : Fin 42 → ((Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ weight i x) ∧ (∃ u, weight i u = h) ∧ count i 28 = t

def Allowed (k t h : ℕ) : Prop :=
  (h = 32 ∧ 1 ≤ t ∧ t ≤ 4 ∧ t + 1 ≤ k ∧ k ≤ 6) ∨
  ((h = 33 ∨ h = 34) ∧ t = 1 ∧ 2 ≤ k ∧ k ≤ 5) ∨
  (h = 35 ∧ t = 1 ∧ 2 ≤ k ∧ k ≤ 4) ∨
  (h = 36 ∧ t = 1 ∧ 2 ≤ k ∧ k ≤ 6)

private def entry2 (a : Fin 6 → ZMod 2) : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x 0 * a 0 + x 1 * a 1
  map_add' x y := by
    simp only [Pi.add_apply, add_mul]
    ac_rfl
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc]

private def entry3 (a : Fin 6 → ZMod 2) : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x 0 * a 0 + x 1 * a 1 + x 2 * a 2
  map_add' x y := by
    simp only [Pi.add_apply, add_mul]
    ac_rfl
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc]

private def entry4 (a : Fin 6 → ZMod 2) : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3
  map_add' x y := by
    simp only [Pi.add_apply, add_mul]
    ac_rfl
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc]

private def entry5 (a : Fin 6 → ZMod 2) : (Fin 5 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3 + x 4 * a 4
  map_add' x y := by
    simp only [Pi.add_apply, add_mul]
    ac_rfl
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc]

private def entry6 (a : Fin 6 → ZMod 2) : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3 + x 4 * a 4 + x 5 * a 5
  map_add' x y := by
    simp only [Pi.add_apply, add_mul]
    ac_rfl
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc]

private def matrix32_1 : Fin 42 → Fin 6 → ZMod 2 :=
  ![![1,1,0,0,0,0], ![1,1,0,0,0,0], ![1,0,1,0,0,0],
    ![1,0,0,1,0,0], ![1,1,1,1,0,0], ![1,1,0,0,1,0],
    ![1,0,1,0,1,0], ![1,1,1,1,1,0], ![1,1,1,0,0,0],
    ![1,1,0,1,0,0], ![1,0,1,1,0,0], ![1,0,0,0,1,0],
    ![1,1,1,0,1,0], ![1,1,1,0,1,0], ![1,1,0,1,1,0],
    ![1,1,0,1,1,0], ![1,1,0,0,0,1], ![1,0,1,0,0,1],
    ![1,0,0,1,0,1], ![1,1,1,1,0,1], ![1,1,0,0,1,1],
    ![1,0,0,1,1,1], ![1,1,1,1,1,1], ![1,1,1,1,1,1],
    ![1,0,0,0,0,1], ![1,1,1,0,0,1], ![1,1,0,1,0,1],
    ![1,0,1,1,0,1], ![1,0,0,0,1,1], ![1,1,1,0,1,1],
    ![1,1,0,1,1,1], ![1,0,1,1,1,1], ![0,1,1,1,1,1],
    ![0,1,1,1,0,0], ![0,1,1,0,1,1], ![0,1,0,1,1,0],
    ![0,1,0,0,0,1], ![0,1,1,0,0,0], ![0,1,0,1,0,0],
    ![0,0,0,0,1,0], ![0,1,0,0,0,0], ![0,0,0,0,0,1]]

private theorem example32_1_2 : Occurs 2 1 32 :=
  ⟨fun j => entry2 (matrix32_1 j), by decide +kernel,
    ⟨![1,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example32_1_3 : Occurs 3 1 32 :=
  ⟨fun j => entry3 (matrix32_1 j), by decide +kernel,
    ⟨![1,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example32_1_4 : Occurs 4 1 32 :=
  ⟨fun j => entry4 (matrix32_1 j), by decide +kernel,
    ⟨![1,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example32_1_5 : Occurs 5 1 32 :=
  ⟨fun j => entry5 (matrix32_1 j), by decide +kernel,
    ⟨![1,0,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example32_1_6 : Occurs 6 1 32 :=
  ⟨fun j => entry6 (matrix32_1 j), by decide +kernel,
    ⟨![1,0,0,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private def matrix32_2 : Fin 42 → Fin 6 → ZMod 2 :=
  ![![1,1,1,0,0,0], ![1,1,1,0,0,0], ![1,0,0,1,0,0],
    ![1,0,1,0,1,0], ![1,1,0,1,1,0], ![1,1,0,0,0,1],
    ![1,0,1,1,0,1], ![1,1,1,1,1,1], ![1,1,1,1,1,1],
    ![1,1,0,0,0,0], ![1,0,1,1,0,0], ![1,0,0,0,1,0],
    ![1,1,1,1,1,0], ![1,1,1,0,0,1], ![1,0,1,0,1,1],
    ![1,1,0,1,1,1], ![1,1,1,1,0,0], ![1,1,0,0,1,0],
    ![1,0,1,1,1,0], ![1,0,1,0,0,1], ![1,1,0,1,0,1],
    ![1,1,1,0,1,1], ![1,1,1,0,1,1], ![1,0,1,0,0,0],
    ![1,1,0,1,0,0], ![1,1,1,0,1,0], ![1,0,0,1,1,0],
    ![1,0,0,0,0,1], ![1,1,1,1,0,1], ![1,1,1,1,0,1],
    ![1,1,0,0,1,1], ![1,0,1,1,1,1], ![0,1,1,1,1,1],
    ![0,1,1,1,1,0], ![0,1,1,1,0,1], ![0,1,0,0,1,1],
    ![0,1,1,0,0,0], ![0,1,1,1,0,0], ![0,1,0,0,1,0],
    ![0,0,1,0,0,1], ![0,0,1,0,0,0], ![0,1,1,0,0,0]]

private theorem example32_2_3 : Occurs 3 2 32 :=
  ⟨fun j => entry3 (matrix32_2 j), by decide +kernel,
    ⟨![1,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example32_2_4 : Occurs 4 2 32 :=
  ⟨fun j => entry4 (matrix32_2 j), by decide +kernel,
    ⟨![1,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example32_2_5 : Occurs 5 2 32 :=
  ⟨fun j => entry5 (matrix32_2 j), by decide +kernel,
    ⟨![1,0,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example32_2_6 : Occurs 6 2 32 :=
  ⟨fun j => entry6 (matrix32_2 j), by decide +kernel,
    ⟨![1,0,0,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private def matrix32_3 : Fin 42 → Fin 6 → ZMod 2 :=
  ![![1,1,1,1,0,0], ![1,1,1,1,0,0], ![1,0,0,0,0,0],
    ![1,0,1,0,1,0], ![1,1,0,1,1,0], ![1,0,1,1,0,1],
    ![1,0,0,1,1,1], ![1,1,1,0,1,1], ![1,0,1,0,0,0],
    ![1,1,0,1,0,0], ![1,1,1,1,1,0], ![1,0,0,1,0,1],
    ![1,1,1,0,0,1], ![1,1,1,0,0,1], ![1,1,0,0,1,1],
    ![1,0,1,1,1,1], ![1,1,0,0,0,0], ![1,0,1,1,0,0],
    ![1,0,0,1,1,0], ![1,1,1,0,1,0], ![1,1,1,1,0,1],
    ![1,1,1,1,0,1], ![1,1,0,1,1,1], ![1,1,0,1,1,1],
    ![1,1,1,0,0,0], ![1,1,0,0,1,0], ![1,0,1,1,1,0],
    ![1,0,1,1,1,0], ![1,0,1,0,0,1], ![1,1,0,1,0,1],
    ![1,1,1,1,1,1], ![1,1,1,1,1,1], ![0,1,1,1,1,1],
    ![0,1,1,1,1,0], ![0,1,1,1,0,1], ![0,1,1,0,1,1],
    ![0,1,1,0,0,0], ![0,1,1,1,0,0], ![0,1,0,1,1,0],
    ![0,0,1,1,0,1], ![0,1,0,1,0,0], ![0,0,1,1,0,0]]

private theorem example32_3_4 : Occurs 4 3 32 :=
  ⟨fun j => entry4 (matrix32_3 j), by decide +kernel,
    ⟨![1,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example32_3_5 : Occurs 5 3 32 :=
  ⟨fun j => entry5 (matrix32_3 j), by decide +kernel,
    ⟨![1,0,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example32_3_6 : Occurs 6 3 32 :=
  ⟨fun j => entry6 (matrix32_3 j), by decide +kernel,
    ⟨![1,0,0,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private def matrix32_4 : Fin 42 → Fin 6 → ZMod 2 :=
  ![![1,1,1,1,1,0], ![1,1,1,1,1,0], ![1,0,0,1,0,0],
    ![1,0,1,0,0,0], ![1,1,0,0,1,0], ![1,0,1,0,1,1],
    ![1,0,0,1,1,1], ![1,1,1,1,0,1], ![1,1,1,1,0,1],
    ![1,1,0,0,0,0], ![1,0,1,0,1,0], ![1,0,0,1,1,0],
    ![1,1,1,1,0,0], ![1,1,1,1,1,1], ![1,1,1,1,1,1],
    ![1,1,0,0,1,1], ![1,1,1,0,1,0], ![1,1,0,1,1,0],
    ![1,0,1,1,0,0], ![1,0,1,1,1,1], ![1,0,1,1,1,1],
    ![1,1,0,1,0,1], ![1,1,1,0,0,1], ![1,0,1,1,1,0],
    ![1,1,0,1,0,0], ![1,1,1,0,0,0], ![1,0,0,0,1,0],
    ![1,1,1,0,1,1], ![1,1,1,0,1,1], ![1,1,0,1,1,1],
    ![1,1,0,1,1,1], ![1,0,1,1,0,1], ![0,1,1,1,0,1],
    ![0,1,1,1,0,0], ![0,1,1,0,1,1], ![0,1,0,1,1,1],
    ![0,1,1,1,1,0], ![0,1,1,0,1,0], ![0,1,0,1,1,0],
    ![0,0,1,1,1,1], ![0,0,1,1,1,0], ![0,1,1,1,1,0]]

private theorem example32_4_5 : Occurs 5 4 32 :=
  ⟨fun j => entry5 (matrix32_4 j), by decide +kernel,
    ⟨![1,0,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example32_4_6 : Occurs 6 4 32 :=
  ⟨fun j => entry6 (matrix32_4 j), by decide +kernel,
    ⟨![1,0,0,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private def matrix33_1 : Fin 42 → Fin 6 → ZMod 2 :=
  ![![1,1,0,0,0,0], ![1,1,0,0,0,0], ![1,0,1,0,0,0],
    ![1,0,1,0,0,0], ![1,0,0,1,0,0], ![1,1,1,1,0,0],
    ![1,1,1,1,0,0], ![1,1,1,1,0,0], ![1,1,0,0,1,0],
    ![1,1,0,0,1,0], ![1,1,0,0,1,0], ![1,0,1,0,1,0],
    ![1,0,1,0,1,0], ![1,0,0,1,1,0], ![1,0,0,1,1,0],
    ![1,1,1,1,1,0], ![1,1,1,1,1,0], ![1,0,0,0,0,0],
    ![1,0,0,0,0,0], ![1,1,1,0,0,0], ![1,1,1,0,0,0],
    ![1,1,1,0,0,0], ![1,1,0,1,0,0], ![1,1,0,1,0,0],
    ![1,1,0,1,0,0], ![1,0,1,1,0,0], ![1,0,0,0,1,0],
    ![1,1,1,0,1,0], ![1,1,1,0,1,0], ![1,1,0,1,1,0],
    ![1,1,0,1,1,0], ![1,0,1,1,1,0], ![1,0,1,1,1,0],
    ![0,1,1,1,1,0], ![0,1,1,1,0,0], ![0,1,1,0,1,0],
    ![0,1,0,1,1,0], ![0,1,0,0,0,0], ![0,1,1,0,0,0],
    ![0,1,0,1,0,0], ![0,0,0,0,1,0], ![0,1,0,0,0,0]]

private theorem example33_1_2 : Occurs 2 1 33 :=
  ⟨fun j => entry2 (matrix33_1 j), by decide +kernel,
    ⟨![1,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example33_1_3 : Occurs 3 1 33 :=
  ⟨fun j => entry3 (matrix33_1 j), by decide +kernel,
    ⟨![1,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example33_1_4 : Occurs 4 1 33 :=
  ⟨fun j => entry4 (matrix33_1 j), by decide +kernel,
    ⟨![1,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example33_1_5 : Occurs 5 1 33 :=
  ⟨fun j => entry5 (matrix33_1 j), by decide +kernel,
    ⟨![1,0,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private def matrix34_1 : Fin 42 → Fin 6 → ZMod 2 :=
  ![![1,1,0,0,0,0], ![1,1,0,0,0,0], ![1,0,1,0,0,0],
    ![1,0,1,0,0,0], ![1,0,0,1,0,0], ![1,1,1,1,0,0],
    ![1,1,1,1,0,0], ![1,1,0,0,1,0], ![1,1,0,0,1,0],
    ![1,1,0,0,1,0], ![1,0,1,0,1,0], ![1,0,1,0,1,0],
    ![1,0,0,1,1,0], ![1,0,0,1,1,0], ![1,1,1,1,1,0],
    ![1,1,1,1,1,0], ![1,1,1,1,1,0], ![1,0,0,0,0,0],
    ![1,0,0,0,0,0], ![1,1,1,0,0,0], ![1,1,1,0,0,0],
    ![1,1,1,0,0,0], ![1,1,0,1,0,0], ![1,1,0,1,0,0],
    ![1,1,0,1,0,0], ![1,0,1,1,0,0], ![1,0,1,1,0,0],
    ![1,0,0,0,1,0], ![1,1,1,0,1,0], ![1,1,1,0,1,0],
    ![1,1,0,1,1,0], ![1,1,0,1,1,0], ![1,1,0,1,1,0],
    ![1,0,1,1,1,0], ![0,1,1,1,0,0], ![0,1,1,0,1,0],
    ![0,1,0,1,1,0], ![0,1,0,0,0,0], ![0,1,1,0,0,0],
    ![0,1,0,1,0,0], ![0,0,0,0,1,0], ![0,1,0,0,0,0]]

private theorem example34_1_2 : Occurs 2 1 34 :=
  ⟨fun j => entry2 (matrix34_1 j), by decide +kernel,
    ⟨![1,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example34_1_3 : Occurs 3 1 34 :=
  ⟨fun j => entry3 (matrix34_1 j), by decide +kernel,
    ⟨![1,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example34_1_4 : Occurs 4 1 34 :=
  ⟨fun j => entry4 (matrix34_1 j), by decide +kernel,
    ⟨![1,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example34_1_5 : Occurs 5 1 34 :=
  ⟨fun j => entry5 (matrix34_1 j), by decide +kernel,
    ⟨![1,0,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private def matrix35_1 : Fin 42 → Fin 6 → ZMod 2 :=
  ![![1,1,0,0,0,0], ![1,1,0,0,0,0], ![1,1,0,0,0,0],
    ![1,1,0,0,0,0], ![1,1,0,0,0,0], ![1,0,1,0,0,0],
    ![1,0,1,0,0,0], ![1,0,1,0,0,0], ![1,0,1,0,0,0],
    ![1,0,0,1,0,0], ![1,0,0,1,0,0], ![1,0,0,1,0,0],
    ![1,1,1,1,0,0], ![1,1,1,1,0,0], ![1,1,1,1,0,0],
    ![1,1,1,1,0,0], ![1,1,1,1,0,0], ![1,0,0,0,0,0],
    ![1,0,0,0,0,0], ![1,0,0,0,0,0], ![1,1,1,0,0,0],
    ![1,1,1,0,0,0], ![1,1,1,0,0,0], ![1,1,1,0,0,0],
    ![1,1,1,0,0,0], ![1,1,0,1,0,0], ![1,1,0,1,0,0],
    ![1,1,0,1,0,0], ![1,1,0,1,0,0], ![1,1,0,1,0,0],
    ![1,1,0,1,0,0], ![1,0,1,1,0,0], ![1,0,1,1,0,0],
    ![1,0,1,1,0,0], ![1,0,1,1,0,0], ![0,1,1,1,0,0],
    ![0,1,1,0,0,0], ![0,1,0,1,0,0], ![0,1,0,0,0,0],
    ![0,1,1,0,0,0], ![0,1,0,1,0,0], ![0,1,0,0,0,0]]

private theorem example35_1_2 : Occurs 2 1 35 :=
  ⟨fun j => entry2 (matrix35_1 j), by decide +kernel,
    ⟨![1,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example35_1_3 : Occurs 3 1 35 :=
  ⟨fun j => entry3 (matrix35_1 j), by decide +kernel,
    ⟨![1,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example35_1_4 : Occurs 4 1 35 :=
  ⟨fun j => entry4 (matrix35_1 j), by decide +kernel,
    ⟨![1,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private def matrix36_1 : Fin 42 → Fin 6 → ZMod 2 :=
  ![![1,1,0,0,0,0], ![1,1,0,0,0,0], ![1,0,0,1,0,0],
    ![1,1,1,1,0,0], ![1,0,0,0,1,0], ![1,1,1,0,1,0],
    ![1,1,0,1,1,0], ![1,0,1,1,1,0], ![1,0,1,1,1,0],
    ![1,0,0,0,0,1], ![1,1,1,0,0,1], ![1,1,1,0,0,1],
    ![1,1,0,1,0,1], ![1,0,1,1,0,1], ![1,1,0,0,1,1],
    ![1,0,1,0,1,1], ![1,0,0,1,1,1], ![1,1,1,1,1,1],
    ![1,0,0,0,0,0], ![1,1,1,0,0,0], ![1,1,1,0,0,0],
    ![1,1,0,1,0,0], ![1,0,1,1,0,0], ![1,1,0,0,1,0],
    ![1,0,1,0,1,0], ![1,0,0,1,1,0], ![1,1,1,1,1,0],
    ![1,1,0,0,0,1], ![1,0,0,1,0,1], ![1,1,1,1,0,1],
    ![1,1,1,1,0,1], ![1,0,0,0,1,1], ![1,1,1,0,1,1],
    ![1,1,1,0,1,1], ![1,1,0,1,1,1], ![1,1,0,1,1,1],
    ![0,1,1,1,1,1], ![0,1,1,0,0,0], ![0,1,0,1,0,0],
    ![0,1,0,0,1,0], ![0,1,0,0,0,1], ![0,1,0,0,0,0]]

private theorem example36_1_2 : Occurs 2 1 36 :=
  ⟨fun j => entry2 (matrix36_1 j), by decide +kernel,
    ⟨![1,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example36_1_3 : Occurs 3 1 36 :=
  ⟨fun j => entry3 (matrix36_1 j), by decide +kernel,
    ⟨![1,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example36_1_4 : Occurs 4 1 36 :=
  ⟨fun j => entry4 (matrix36_1 j), by decide +kernel,
    ⟨![1,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example36_1_5 : Occurs 5 1 36 :=
  ⟨fun j => entry5 (matrix36_1 j), by decide +kernel,
    ⟨![1,0,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem example36_1_6 : Occurs 6 1 36 :=
  ⟨fun j => entry6 (matrix36_1 j), by decide +kernel,
    ⟨![1,0,0,0,0,0], by decide +kernel⟩, by decide +kernel⟩

private theorem attain32_1 (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 6) : Occurs k 1 32 := by
  have ks : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases ks with rfl | rfl | rfl | rfl | rfl
  · exact example32_1_2
  · exact example32_1_3
  · exact example32_1_4
  · exact example32_1_5
  · exact example32_1_6

private theorem attain32_2 (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 6) : Occurs k 2 32 := by
  have ks : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases ks with rfl | rfl | rfl | rfl
  · exact example32_2_3
  · exact example32_2_4
  · exact example32_2_5
  · exact example32_2_6

private theorem attain32_3 (k : ℕ) (lo : 4 ≤ k) (hi : k ≤ 6) : Occurs k 3 32 := by
  have ks : k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases ks with rfl | rfl | rfl
  · exact example32_3_4
  · exact example32_3_5
  · exact example32_3_6

private theorem attain32_4 (k : ℕ) (lo : 5 ≤ k) (hi : k ≤ 6) : Occurs k 4 32 := by
  have ks : k = 5 ∨ k = 6 := by omega
  rcases ks with rfl | rfl
  · exact example32_4_5
  · exact example32_4_6

private theorem attain33_1 (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 5) : Occurs k 1 33 := by
  have ks : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases ks with rfl | rfl | rfl | rfl
  · exact example33_1_2
  · exact example33_1_3
  · exact example33_1_4
  · exact example33_1_5

private theorem attain34_1 (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 5) : Occurs k 1 34 := by
  have ks : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases ks with rfl | rfl | rfl | rfl
  · exact example34_1_2
  · exact example34_1_3
  · exact example34_1_4
  · exact example34_1_5

private theorem attain35_1 (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 4) : Occurs k 1 35 := by
  have ks : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases ks with rfl | rfl | rfl
  · exact example35_1_2
  · exact example35_1_3
  · exact example35_1_4

private theorem attain36_1 (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 6) : Occurs k 1 36 := by
  have ks : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases ks with rfl | rfl | rfl | rfl | rfl
  · exact example36_1_2
  · exact example36_1_3
  · exact example36_1_4
  · exact example36_1_5
  · exact example36_1_6

theorem realizable {k t h : ℕ} (a : Allowed k t h) : Occurs k t h := by
  rcases a with ⟨rfl,l,u,kt,ku⟩ | ⟨he,rfl,l,u⟩ | ⟨rfl,rfl,l,u⟩ | ⟨rfl,rfl,l,u⟩
  · have cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact attain32_1 k kt ku
    · exact attain32_2 k kt ku
    · exact attain32_3 k kt ku
    · exact attain32_4 k kt ku
  · rcases he with rfl | rfl
    · exact attain33_1 k l u
    · exact attain34_1 k l u
  · exact attain35_1 k l u
  · exact attain36_1 k l u

end HeavySpectrum
