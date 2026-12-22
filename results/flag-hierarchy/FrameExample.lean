module

public import Energy
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-! Eight rows with four repeated pairs of columns. -/
@[expose] public section
namespace ThreeWeight.Sharp

abbrev Message := Fin 8 → ZMod 2

def rows : Fin 8 → Word :=
  ![![1,1,0,0,1,1,1,1,1,1,0,1,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,1,1,1,1,1,1,1,1,0,0,1,1,0,1,1,1,0,1,0,0,1],
    ![1,1,1,1,0,0,1,1,1,1,0,1,1,0,1,1,1,0,0,1,1,0,1,0,1,0,1,0,1,1,1,0,1,0,0,0,1,0,0,1,0,1,0,1,0,1,0,1],
    ![0,0,0,0,0,0,1,1,0,0,0,0,0,1,0,1,0,0,1,0,1,1,1,1,0,0,0,1,0,1,0,1,0,0,1,1,1,0,1,0,1,0,0,1,0,1,0,1],
    ![0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,1,0,1,0,1,1,0,1,1,0,0,1,1,1,0,1,0,1,0,1,1,0,1,0,1,1,0,1,1,0,0,1,1],
    ![0,0,0,0,0,0,0,0,0,1,1,0,0,1,1,1,0,0,1,1,1,0,0,0,1,1,1,1,0,1,1,0,0,1,1,1,0,0,1,1,1,0,0,0,1,1,1,1],
    ![0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,0,0,0,0,0,1,1,1,1,1,1,1,0,0,0,1,1,1,1,1,0,0,0,0,0,1,1,1,1,1,1,1],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]

def encode (x : Message) : Word :=
  x 0 • rows 0 + x 1 • rows 1 + x 2 • rows 2 + x 3 • rows 3 +
  x 4 • rows 4 + x 5 • rows 5 + x 6 • rows 6 + x 7 • rows 7

def generator : Message →ₗ[ZMod 2] Word where
  toFun := encode
  map_add' x y := by
    simp only [encode, Pi.add_apply, add_smul]
    ac_rfl
  map_smul' a x := by simp only [encode, Pi.smul_apply, smul_add, smul_assoc, RingHom.id_apply]

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private theorem weights : ∀ x : Message, x ≠ 0 →
    weight (encode x) = 20 ∨ weight (encode x) = 24 ∨ weight (encode x) = 28 := by decide +kernel

private theorem inj : Function.Injective generator := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  have w := weights x h
  change encode x = 0 at hx
  simp [hx, weight] at w

theorem spec :
    Module.finrank (ZMod 2) generator.range = 8 ∧ FullSupport generator.range ∧
    AllowedWeights generator.range := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fin_fun]
  · have h : ∀ i : Position, ∃ x : Message, encode x i ≠ 0 := by decide +kernel
    intro i
    obtain ⟨x,hx⟩ := h i
    exact ⟨⟨_,x,rfl⟩,hx⟩
  · rintro ⟨_, x, rfl⟩ h
    exact weights x (by intro he; subst x; exact h (Subtype.ext (map_zero _)))
end ThreeWeight.Sharp
