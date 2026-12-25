module
public import Mass32Incidence

/-! Ordered pairs and triples of distinct nearest codewords, then
inclusion-exclusion through the final nonzero term. -/
@[expose] public section
namespace ThreeWeight.General.Mass32
open Finset
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

/-- Number of errors of weight six in the coset y + D. -/
def multi (D : Space 32) (y : Vec32) := (near D y 6).card

theorem single_six (D : Space 32) (hk : Module.finrank (ZMod 2) D = 11) :
    (∑ y : Vec32, multi D y) = 2048 * 906192 := by
  unfold multi
  rw [first D hk,show Nat.choose 32 6 = 906192 by decide +kernel]

/-- Ordered pairs, summed over the entire cube. The first coordinate
of the pair is translated to the zero codeword. -/
theorem pairs_six (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    (∑ y : Vec32, multi D y * (multi D y - 1)) = 2048 * 458304 := by
  have e := rooted D 6 (fun m => m - 1)
  rw [sum_congr (s₁ := words 6) rfl (other_count D hd),first_through D hd hk,total_words D hk] at e
  exact e

/-- Ordered triples of distinct weight-six errors in one coset.
Removing the diagonal from the square of the number of additional
representatives leaves the 496 · 180 ordered intersections. -/
theorem triples_six (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (hint : Intersections D) :
    (∑ y : Vec32, multi D y * (multi D y - 1) * (multi D y - 2)) = 2048 * 89280 := by
  have e := rooted D 6 (fun m => (m - 1) ^ 2)
  have replace (y : Vec32) (hy : y ∈ words 6) :
      ((near D y 6).card - 1) ^ 2 = (through D y).card ^ 2 := by
    rw [other_count D hd y hy]
  rw [sum_congr (s₁ := words 6) rfl replace,second_through D hd hk hint,total_words D hk] at e
  have diagonal (y : Vec32) :
      (near D y 6).card * ((near D y 6).card - 1) ^ 2 =
        multi D y * (multi D y - 1) * (multi D y - 2) + multi D y * (multi D y - 1) :=
    (by decide : ∀ m : Fin 4, m.val * (m.val - 1)^2 =
      m.val * (m.val-1) * (m.val-2) + m.val * (m.val-1))
      ⟨_,Nat.lt_succ_of_le (at_most_three D hd hk y)⟩
  simp only [diagonal,sum_add_distrib,pairs_six D hd hk] at e
  omega

theorem sixth_layer (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (hint : Intersections D) :
    Nat.card {y : Vec32 // layer D y 6} = 691920 * 2048 := by
  have row (y : Vec32) :
      6 * (if distance D y = 6 then 1 else 0) + 3 * (multi D y * (multi D y - 1)) =
        6 * multi D y + multi D y * (multi D y - 1) * (multi D y - 2) := by
    simp only [← near_distance hd y 6 (by decide)]
    exact (by decide : ∀ m : Fin 4, 6 * (if 0 < m.val then 1 else 0) +
      3 * (m.val * (m.val - 1)) = 6 * m.val + m.val * (m.val - 1) * (m.val - 2))
        ⟨_,Nat.lt_succ_of_le (at_most_three D hd hk y)⟩
  have e := sum_congr (s₁ := univ) rfl (fun y _ => row y)
  simp only [sum_add_distrib,← mul_sum,← layer_card,pairs_six D hd hk,
    triples_six D hd hk hint,single_six D hk] at e
  omega

/-- Refine layer six by the number of nearest words, before quotienting. -/
theorem six_multiplicities (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (hint : Intersections D) :
    Nat.card {y : Vec32 // multi D y = 1} = 492528 * 2048 ∧
    Nat.card {y : Vec32 // multi D y = 2} = 184512 * 2048 ∧
    Nat.card {y : Vec32 // multi D y = 3} = 14880 * 2048 := by
  have p (y : Vec32) :
      multi D y = (if multi D y = 1 then 1 else 0) +
          2 * (if multi D y = 2 then 1 else 0) + 3 * (if multi D y = 3 then 1 else 0) ∧
      multi D y * (multi D y - 1) = 2 * (if multi D y = 2 then 1 else 0) +
          6 * (if multi D y = 3 then 1 else 0) ∧
      multi D y * (multi D y - 1) * (multi D y - 2) = 6 * (if multi D y = 3 then 1 else 0) :=
    (by decide : ∀ m : Fin 4,
      m.val = (if m.val = 1 then 1 else 0) + 2 * (if m.val = 2 then 1 else 0) +
        3 * (if m.val = 3 then 1 else 0) ∧
      m.val * (m.val - 1) = 2 * (if m.val = 2 then 1 else 0) + 6 * (if m.val = 3 then 1 else 0) ∧
      m.val * (m.val - 1) * (m.val - 2) = 6 * (if m.val = 3 then 1 else 0))
      ⟨_,Nat.lt_succ_of_le (at_most_three D hd hk y)⟩
  have s := sum_congr (s₁ := univ) rfl (fun y _ => (p y).1)
  have t := sum_congr (s₁ := univ) rfl (fun y _ => (p y).2.1)
  have u := sum_congr (s₁ := univ) rfl (fun y _ => (p y).2.2)
  simp only [sum_add_distrib,← mul_sum,single_six D hk,pairs_six D hd hk,
    triples_six D hd hk hint] at s t u
  simp only [nat_card_eq_sum]
  omega

end
end ThreeWeight.General.Mass32
