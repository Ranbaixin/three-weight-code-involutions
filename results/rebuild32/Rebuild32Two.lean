module
public import Hit32Words

/-! Exact recognition of a mask with two set bits. All argument sizes
are covered. Bit operations are performed on natural numbers. -/
@[expose] public section
namespace ThreeWeight.General.Rebuild32.Q2
open Finset Sep32 Sharp32 Mass32
open Odd32 (I idx)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192


def ExactlyTwo {α : Type} (A : α → Prop) :=
  ∃ i j, i ≠ j ∧ ∀ k, A k ↔ k = i ∨ k = j

theorem nonzero (x : ℕ) : x ≠ 0 ↔ ∃ i, x.testBit i = true := by
  refine ⟨fun h => ?_,?_⟩
  · by_contra! n
    apply h
    apply Nat.eq_of_testBit_eq
    intro j
    simp [n]
  rintro ⟨i,t⟩ rfl
  simp at t

theorem drop_law (x : ℕ) (h : x ≠ 0) :
    ∃ i, x.testBit i = true ∧ ∀ j,
      (x &&& (x-1)).testBit j = true ↔ x.testBit j = true ∧ j ≠ i := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x % 2 = 1
    · refine ⟨0,Nat.mod_two_eq_one_iff_testBit_zero.mp e,?_⟩
      have g : (x-1)/2 = x/2 := by omega
      rintro (_|j)
      · rw [Nat.testBit_and];simp [show (x-1) % 2 = 0 by omega]
      rw [Nat.testBit_and];simp [Nat.testBit_succ,g]
    have z : x % 2 = 0 := by omega
    have r : (x-1)/2 = x/2-1 := by omega
    obtain ⟨i,b,q⟩ := ih (x/2) (by omega) (by omega)
    refine ⟨i+1,by rw [Nat.testBit_succ];exact b,?_⟩
    rintro (_|j)
    · rw [Nat.testBit_and];simp [z]
    rw [Nat.testBit_and]
    simpa only [Nat.testBit_and,Nat.testBit_succ,r,Nat.succ_ne_succ_iff] using q j

theorem singleton_law (x : ℕ) :
    (x ≠ 0 ∧ x &&& (x-1) = 0) ↔ ∃ i, ∀ j, x.testBit j = true ↔ j = i := by
  by_cases z : x = 0
  · subst x
    refine ⟨fun r => (r.1 rfl).elim,?_⟩
    rintro ⟨i,h⟩
    have k := (h i).mpr rfl
    simp at k
  obtain ⟨i,hi,g⟩ := drop_law x z
  refine ⟨fun t => ⟨i,fun j => ⟨fun b => ?_,fun h => h.symm ▸ hi⟩⟩,?_⟩
  · by_contra e
    have w := (g j).mpr ⟨b,e⟩
    rw [t.2] at w
    simp at w
  rintro ⟨a,q⟩
  refine ⟨z,?_⟩
  by_contra n
  obtain ⟨j,b⟩ := (nonzero _).mp n
  have k := (g j).mp b
  exact k.2 (((q j).mp k.1).trans ((q i).mp hi).symm)

theorem drop_twice (x : ℕ) :
    let y := x &&& (x-1)
    y ≠ 0 ∧ y &&& (y-1) = 0 ↔ ExactlyTwo (fun j => x.testBit j = true) := by
  dsimp
  rw [singleton_law]
  by_cases z : x = 0
  · subst x
    constructor
    · rintro ⟨i,h⟩
      have t := (h i).mpr rfl
      simp at t
    rintro ⟨i,j,_,h⟩
    have t := (h i).mpr (Or.inl rfl)
    simp at t
  obtain ⟨i,b,g⟩ := drop_law x z
  constructor
  · rintro ⟨j,q⟩
    have k := (g j).mp ((q j).mpr rfl)
    refine ⟨i,j,k.2.symm,fun t => ?_⟩
    by_cases u : t = i
    · subst t; simp [b]
    simpa only [u,ne_eq,not_false_eq_true,and_true,false_or] using (g t).symm.trans (q t)
  rintro ⟨a,d,n,h⟩
  dsimp only at h
  rcases (h i).mp b with rfl|rfl
  · refine ⟨d,fun j => ?_⟩
    rw [g,h]
    by_cases r : j = i
    · subst j; simp [n]
    simp [r]
  refine ⟨a,fun j => ?_⟩
  rw [g,h]
  by_cases r : j = i
  · subst j; simp [n.symm]
  simp [r]

end
end ThreeWeight.General.Rebuild32.Q2
