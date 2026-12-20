module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-! A separate classical benchmark using the systematic generator with rows
1000110, 0100101, 0010011 and 0001111. -/

@[expose] public section
namespace Hamming7

abbrev Message := Fin 4 → ZMod 2
abbrev Word := Fin 7 → ZMod 2

def hammingDist (x y : Word) : ℕ := (Finset.univ.filter fun i => x i ≠ y i).card

def encode (m : Message) : Word :=
  ![m 0, m 1, m 2, m 3, m 0 + m 1 + m 3, m 0 + m 2 + m 3, m 1 + m 2 + m 3]

def generator : Message →ₗ[ZMod 2] Word where
  toFun := encode
  map_add' := by decide
  map_smul' := by decide

theorem injective : Function.Injective generator := by
  change ∀ m n : Message, encode m = encode n → m = n
  decide

theorem dimension : Module.finrank (ZMod 2) generator.range = 4 := by
  rw [LinearMap.finrank_range_of_inj injective, Module.finrank_fin_fun]

theorem distances :
    (∀ m n : Message, m ≠ n → 3 ≤ hammingDist (encode m) (encode n)) ∧
    hammingDist (encode 0) (encode ![1,0,0,0]) = 3 := by decide

theorem minimum_distance :
    (∀ x ∈ generator.range, ∀ y ∈ generator.range, x ≠ y → 3 ≤ hammingDist x y) ∧
    (∃ x ∈ generator.range, ∃ y ∈ generator.range, hammingDist x y = 3) := by
  constructor
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ h
    exact distances.1 m n (fun e => h (congrArg generator e))
  · exact ⟨_, ⟨0, rfl⟩, _, ⟨![1,0,0,0], rfl⟩, distances.2⟩

def distribution : List Nat :=
  (List.range 8).map fun k => (Finset.univ.filter fun m : Message =>
    hammingDist (encode m) 0 = k).card

theorem weight_distribution : distribution = [1,0,0,7,7,0,0,1] := by decide

set_option maxRecDepth 16384 in
theorem covering : ∀ x : Word, ∃ m : Message, hammingDist x (encode m) ≤ 1 := by decide

end Hamming7
