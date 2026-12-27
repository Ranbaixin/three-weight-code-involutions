module
public import CodeSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
@[expose] public section
namespace Puncture
open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000

def K (n w j : ℕ) : ℤ := ∑ i ∈ range (j+1),
  (-1:ℤ)^i * (Nat.choose w i : ℤ) * (Nat.choose (n-w) (j-i) : ℤ)

def numerator (z : ℕ) (a b c : ℤ) (j : ℕ) :=
  K (48-z) 0 j + a * K (48-z) 20 j + b * K (48-z) 24 j + c * K (48-z) 28 j

/-- This is exactly a necessary-condition test. A point passing it need not be a code. -/
def feasible (z : ℕ) (p : ℤ) : Prop :=
  ∃ a b c : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 255 ∧
    48 + 8*a - 8*c = 256*(z:ℤ) ∧
    48^2 + 64*a + 64*c = 256*(48+2*p) ∧
    (Nat.choose z 2 : ℤ) ≤ p ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 4 → 0 ≤ numerator z a b c j ∧ 256 ∣ numerator z a b c j

theorem upper (z : ℕ) (p : ℤ) (h : feasible z p) :
    p ≤ 12 ∧ (z=4 → p ≤ 9) ∧ z ≠ 5 := by
  obtain ⟨a,b,c,_,hb,_,e,d,m,r,k⟩ := h
  have i := (k 3 (by decide) (by decide)).1
  refine ⟨by linarith,?_,?_⟩
  · rintro rfl
    have t : numerator 4 a b c 3 = 13244 + a * (-76) + b * 76 + c * (-28) := by
      unfold numerator
      rw [show K (48-4) 0 3 = 13244 by decide,show K (48-4) 20 3 = -76 by decide,
        show K (48-4) 24 3 = 76 by decide,show K (48-4) 28 3 = -28 by decide]
    rw [t] at i
    norm_num at d
    omega
  · rintro rfl
    have t : numerator 5 a b c 3 = 12341 + a * (-59) + b * 85 + c * (-91) := by
      unfold numerator
      rw [show K (48-5) 0 3 = 12341 by decide,show K (48-5) 20 3 = -59 by decide,
        show K (48-5) 24 3 = 85 by decide,show K (48-5) 28 3 = -91 by decide]
    rw [t] at i
    rw [show Nat.choose 5 2 = 10 by decide] at r
    norm_num at d r
    linarith

theorem best : (∀ z ≤ 3, IsGreatest {p : ℤ | feasible z p} 12) ∧
    IsGreatest {p : ℤ | feasible 4 p} 9 ∧ ¬ ∃ p : ℤ, feasible 5 p := by
  have witness (z : ℕ) (hz : z ≤ 4) : feasible z (if z = 4 then 9 else 12) := by
    let p : ℤ := if z = 4 then 9 else 12
    refine ⟨75 + 4*p + 16*z,99 - 8*p,81 + 4*p - 16*z,?_⟩
    dsimp only [p]
    have t : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
    rcases t with rfl|rfl|rfl|rfl|rfl <;>
      refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩ <;>
      intro j l r <;> have t : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    all_goals rcases t with rfl|rfl|rfl|rfl <;> decide
  refine ⟨fun z hz => ⟨?_,fun p h => (upper z p h).1⟩,
    ⟨witness 4 (by decide),fun p h => (upper 4 p h).2.1 rfl⟩,
    fun ⟨p,h⟩ => (upper 5 p h).2.2 rfl⟩
  simpa [show z ≠ 4 by omega] using witness z (by omega)
end Puncture
