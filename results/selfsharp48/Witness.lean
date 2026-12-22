module

public import Solution
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-! A full-support example one dimension below the search. -/
@[expose] public section
namespace ThreeWeight.Example8

abbrev Message := Fin 8 → ZMod 2

def rows : Fin 8 → Word :=
  ![![0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,1,1,1,1,1,1,0,0,0,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,1,1,1,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,1,1,1,0,0,0],
    ![1,0,1,1,0,1,1,0,1,0,0,0,0,0,0,1,0,1,1,0,1,0,0,0,0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,1,0,1,1,0,1],
    ![0,1,1,0,1,1,0,1,1,0,0,0,0,0,0,0,1,1,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,1,1,0,1,1],
    ![0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,1,1,1,0,1,0,1,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,1,0,1,0,1,1,0,1,1],
    ![0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,1,0,1,0,1,0,1,1,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,1,1,1,1,0,1,1,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,1,0,1,1,0,1,0,1,1,0,1,1,1,1,0,1,1,0,1,0,1,1,0,1,1,0,1],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,1,1,1,1,0,1,1,0,1,0,1,1,0,1,0,1,1,0,1,1,0,1,1]]

def encode (x : Message) : Word :=
  x 0 • rows 0 + x 1 • rows 1 + x 2 • rows 2 + x 3 • rows 3 +
  x 4 • rows 4 + x 5 • rows 5 + x 6 • rows 6 + x 7 • rows 7

def generator : Message →ₗ[ZMod 2] Word where
  toFun := encode
  map_add' x y := by
    simp only [encode, Pi.add_apply, add_smul]
    ac_rfl
  map_smul' a x := by simp only [encode, Pi.smul_apply, smul_add, smul_assoc, RingHom.id_apply]

def step (i : Position) : Position :=
  ⟨3 * (i.val / 3) + (i.val + 1) % 3, by omega⟩

def rotation : Equiv.Perm Position where
  toFun := step
  invFun := fun i => step (step i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def next (x : Message) : Message :=
  ![x 0, x 1, x 3, x 2 + x 3, x 5, x 4 + x 5, x 7, x 6 + x 7]

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private theorem weights : ∀ x : Message, x ≠ 0 →
    weight (encode x) = 20 ∨ weight (encode x) = 24 ∨ weight (encode x) = 28 := by decide +kernel

private theorem rotates : ∀ x : Message, (fun i => encode x (step i)) = encode (next x) := by
  decide +kernel

private theorem inj : Function.Injective generator := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  have w := weights x h
  change encode x = 0 at hx
  simp [hx, weight] at w

theorem example_spec :
    Module.finrank (ZMod 2) generator.range = 8 ∧ FullSupport generator.range ∧
    AllowedWeights generator.range ∧ Preserves generator.range rotation ∧
    (∀ i, rotation (rotation (rotation i)) = i) ∧ (∀ i, rotation i ≠ i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fin_fun]
  · have h : ∀ i : Position, ∃ x : Message, encode x i ≠ 0 := by decide +kernel
    intro i
    obtain ⟨x, hx⟩ := h i
    exact ⟨⟨_, x, rfl⟩, hx⟩
  · rintro ⟨_, x, rfl⟩ h
    exact weights x (by intro he; subst x; exact h (Subtype.ext (map_zero _)))
  · rintro ⟨_, x, rfl⟩
    exact ⟨next x, (rotates x).symm⟩
  · exact show ∀ i, step (step (step i)) = i by decide +kernel
  · exact show ∀ i, step i ≠ i by decide +kernel

theorem example_exists : ∃ (C : Code) (p : Equiv.Perm Position),
    Module.finrank (ZMod 2) C = 8 ∧ FullSupport C ∧ AllowedWeights C ∧
    Preserves C p ∧ (∀ i, p (p (p i)) = i) ∧ (∀ i, p i ≠ i) := by
  exact ⟨_, _, example_spec⟩

end ThreeWeight.Example8
