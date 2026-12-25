module
public import Orbit32Weight
import Mathlib.Tactic.FinCases

/-! The coordinate forms for the last ten rows of the power-3 parent.
Equality with those rows and the weights on all messages are checked in Lean. -/
@[expose] public section
namespace ThreeWeight.General.Sharp32.Orbit32
open ThreeWeight.General.Sep32
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096

private def encode3 (x : Point) : Output :=
  ![0,
    x 0 + x 5,
    x 1 + x 8,
    x 0 + x 1 + x 5 + x 6 + x 7 + x 8,
    x 2 + x 6 + x 8,
    x 0 + x 2 + x 5 + x 6 + x 7 + x 8 + x 9,
    x 1 + x 2 + x 5 + x 6 + x 7 + x 9,
    x 0 + x 1 + x 2 + x 7,
    x 3 + x 6 + x 8 + x 9,
    x 0 + x 3 + x 5 + x 8 + x 9,
    x 1 + x 3 + x 5 + x 6,
    x 0 + x 1 + x 3 + x 6 + x 7,
    x 2 + x 3 + x 5 + x 8,
    x 0 + x 2 + x 3 + x 6 + x 7 + x 8 + x 9,
    x 1 + x 2 + x 3 + x 5 + x 7,
    x 0 + x 1 + x 2 + x 3 + x 7 + x 9,
    x 4 + x 6 + x 7 + x 8,
    x 0 + x 4 + x 6 + x 9,
    x 1 + x 4 + x 6 + x 7 + x 9,
    x 0 + x 1 + x 4 + x 7 + x 8,
    x 2 + x 4 + x 8 + x 9,
    x 0 + x 2 + x 4 + x 9,
    x 1 + x 2 + x 4 + x 5 + x 7 + x 9,
    x 0 + x 1 + x 2 + x 4 + x 5 + x 6 + x 8 + x 9,
    x 3 + x 4 + x 6,
    x 0 + x 3 + x 4 + x 7 + x 8 + x 9,
    x 1 + x 3 + x 4 + x 5 + x 6 + x 8,
    x 0 + x 1 + x 3 + x 4 + x 5 + x 6 + x 9,
    x 2 + x 3 + x 4 + x 5 + x 7 + x 8,
    x 0 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7,
    x 1 + x 2 + x 3 + x 4 + x 5 + x 9,
    x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 7 + x 8 + x 9]

private def generator3 : Point →ₗ[B] Output where
  toFun := encode3
  map_add' x y := by
    funext r
    fin_cases r <;> simp [encode3] <;> ac_rfl
  map_smul' a x := by
    funext r
    fin_cases r <;> simp [encode3, smul_eq_mul, mul_add]

private def total3 (a b c d e f g h i j : B) : ℕ :=
  Nat.add (bit (0)) (
  Nat.add (bit (a + f)) (
  Nat.add (bit (b + i)) (
  Nat.add (bit (a + b + f + g + h + i)) (
  Nat.add (bit (c + g + i)) (
  Nat.add (bit (a + c + f + g + h + i + j)) (
  Nat.add (bit (b + c + f + g + h + j)) (
  Nat.add (bit (a + b + c + h)) (
  Nat.add (bit (d + g + i + j)) (
  Nat.add (bit (a + d + f + i + j)) (
  Nat.add (bit (b + d + f + g)) (
  Nat.add (bit (a + b + d + g + h)) (
  Nat.add (bit (c + d + f + i)) (
  Nat.add (bit (a + c + d + g + h + i + j)) (
  Nat.add (bit (b + c + d + f + h)) (
  Nat.add (bit (a + b + c + d + h + j)) (
  Nat.add (bit (e + g + h + i)) (
  Nat.add (bit (a + e + g + j)) (
  Nat.add (bit (b + e + g + h + j)) (
  Nat.add (bit (a + b + e + h + i)) (
  Nat.add (bit (c + e + i + j)) (
  Nat.add (bit (a + c + e + j)) (
  Nat.add (bit (b + c + e + f + h + j)) (
  Nat.add (bit (a + b + c + e + f + g + i + j)) (
  Nat.add (bit (d + e + g)) (
  Nat.add (bit (a + d + e + h + i + j)) (
  Nat.add (bit (b + d + e + f + g + i)) (
  Nat.add (bit (a + b + d + e + f + g + j)) (
  Nat.add (bit (c + d + e + f + h + i)) (
  Nat.add (bit (a + c + d + e + f + g + h)) (
  Nat.add (bit (b + c + d + e + f + j)) (bit (a + b + c + d + e + f + h + i + j))))))))))))))))))))))))))))))))

private theorem count3 (x : Point) :
    wt (generator3 x) = total3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) := by
  rw [countBits_eq]
  rfl

private theorem values3 : ∀ a b c d e f g h i j : B,
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0 ∧ j = 0) ∨
    total3 a b c d e f g h i j = 12 ∨ total3 a b c d e f g h i j = 16 ∨
    total3 a b c d e f g h i j = 20 := by decide +kernel

theorem good3 : Good rows3 := by
  apply good_of_encoder rows3 generator3 (by decide +kernel) (by decide +kernel)
  intro x hx
  rw [count3]
  rcases values3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) with h|h
  · exfalso
    apply hx
    funext r
    rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    fin_cases r <;> simp_all
  · exact h

end
end ThreeWeight.General.Sharp32.Orbit32
