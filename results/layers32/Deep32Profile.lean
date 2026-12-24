module
public import Mass32
public import Odd32
public import Deep32Fibres

/-! The covering radius and all nine coset layers, with no conditional premises. -/
@[expose] public section
namespace ThreeWeight.General.Deep32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- Distances and counts of vectors in the ambient binary cube. -/
theorem distribution (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    (∀ y : W, ∃ x : D, wt (x.val+y) ≤ 8) ∧
    (∃ y : W, ∀ x : D, 8 ≤ wt (x.val+y)) ∧
    (∀ j : ℕ, Nat.card {y : W // layer D y j} = profile.getD j 0 * 2048) :=
  layers_of_odd D hd hk (Odd32.all_odd D hd hk)

/-- Count actual elements of the quotient by their minimum weight. -/
theorem quotient_counts (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (j : ℕ) :
    Nat.card {s : W ⧸ D // ∃ y : W, D.mkQ y = s ∧ layer D y j} =
    [1,32,496,4960,35960,201376,691920,842208,320199].getD j 0 := by
  have h := (distribution D hd hk).2.2 j
  rw [class_card,total_words D hk] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2048) h

theorem distances (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (j : ℕ) :
    (∃ y : W, layer D y j) ↔ j ≤ 8 :=
  reachable_of_odd D hd hk (Odd32.all_odd D hd hk) j

theorem holes (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {y : W // ∀ x : D, 8 ≤ wt (x.val+y)} = 655767552 ∧
    Nat.card {y : W // layer D y 8} = 655767552 :=
  farthest_of_odd D hd hk (Odd32.all_odd D hd hk)

end
end ThreeWeight.General.Deep32
