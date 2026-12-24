module
public import Universal
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-! A lower witness for the short-code obstruction. The nine rows have masks
255, 1628, 2387, 13095, 20569, 37709, 70211, 135729, 266614,
with bit zero at the first coordinate. -/
@[expose] public section
namespace ThreeWeight.General.Example19
private abbrev Input := Fin 9 → ZMod 2
private abbrev Output := Fin 19 → ZMod 2
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2048

private def encode (x : Input) : Output :=
  ![x 0 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7,
    x 0 + x 2 + x 3 + x 6 + x 8,
    x 0 + x 1 + x 3 + x 5 + x 8,
    x 0 + x 1 + x 4 + x 5,
    x 0 + x 1 + x 2 + x 4 + x 7 + x 8,
    x 0 + x 3 + x 7 + x 8,
    x 0 + x 1 + x 2 + x 4 + x 5 + x 6 + x 8,
    x 0,
    x 2 + x 3 + x 5 + x 8,
    x 1 + x 3 + x 5 + x 6 + x 7,
    x 1,
    x 2,
    x 3 + x 4 + x 5 + x 6 + x 7 + x 8,
    x 3,
    x 4,
    x 5,
    x 6,
    x 7,
    x 8]

private def generator : Input →ₗ[ZMod 2] Output where
  toFun := encode
  map_add' x y := by
    funext r
    fin_cases r <;> simp [encode] <;> ac_rfl
  map_smul' a x := by
    funext r
    fin_cases r <;> simp [encode, smul_eq_mul, mul_add]

private def bit (x : ZMod 2) : ℕ := if x ≠ 0 then 1 else 0

/-- Expanded Hamming weight for nine input bits. The lemma count connects
this arithmetic expression to the weight of the actual linear map. -/
private def total (a b c d e f g h i : ZMod 2) : ℕ :=
  bit (a + c + d + e + f + g + h) + (
  bit (a + c + d + g + i) + (
  bit (a + b + d + f + i) + (
  bit (a + b + e + f) + (
  bit (a + b + c + e + h + i) + (
  bit (a + d + h + i) + (
  bit (a + b + c + e + f + g + i) + (
  bit (a) + (
  bit (c + d + f + i) + (
  bit (b + d + f + g + h) + (
  bit (b) + (
  bit (c) + (
  bit (d + e + f + g + h + i) + (
  bit (d) + (
  bit (e) + (
  bit (f) + (
  bit (g) + (
  bit (h) + (
  bit (i)))))))))))))))))))

private def countBits : (n : ℕ) → (Fin n → ZMod 2) → ℕ
  | 0, _ => 0
  | n+1, w => bit (w 0) + countBits n (fun r => w r.succ)

private theorem countBits_eq (n : ℕ) (w : Fin n → ZMod 2) :
    wt w = countBits n w := by
  induction n with
  | zero => simp [wt, countBits]
  | succ n ih =>
    rw [countBits, ← ih, wt, wt, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    rfl

private theorem count (x : Input) :
    wt (encode x) = total (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) := by
  rw [countBits_eq]
  rfl

private theorem values : ∀ a b c d e f g h i : ZMod 2,
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0) ∨
    6 ≤ total a b c d e f g h i := by decide +kernel

private theorem weights (x : Input) (hx : x ≠ 0) : 6 ≤ wt (encode x) := by
  rw [count]
  rcases values (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) with h|h
  · exfalso
    apply hx
    funext r
    rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
    fin_cases r <;> simp_all
  · exact h

private theorem inj : Function.Injective generator := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  have w := weights x h
  change encode x = 0 at hx
  simp [hx, wt] at w

theorem attain :
    ∃ C : Space 19, (∀ x : C, x ≠ 0 → 6 ≤ wt x.val) ∧
      Module.finrank (ZMod 2) C = 9 ∧ (∃ x : C, wt x.val = 6) := by
  refine ⟨generator.range, ?_, ?_, ?_⟩
  · rintro ⟨_, x, rfl⟩ h
    exact weights x (by intro he; subst x; exact h (Subtype.ext (map_zero _)))
  · rw [LinearMap.finrank_range_of_inj inj, Module.finrank_pi, Fintype.card_fin]
  · let x : Input := ![0,1,0,0,0,0,0,0,0]
    refine ⟨⟨generator x,x,rfl⟩,?_⟩
    change wt (encode x) = 6
    rw [count]
    unfold x
    decide +kernel

end ThreeWeight.General.Example19
