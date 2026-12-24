module
public import Tail32Spec
public import Odd32

/-! No-carry arithmetic for 186 parallel intersection tests. -/
@[expose] public section
namespace ThreeWeight.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

abbrev Lane := Fin 186

def one := 0x111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111
def high := 0x888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888
def hit (x : ℕ) := (x &&& high) != 0

def place (j : Lane) := 2 ^ (4*j.val)

def pack (x b z : ℕ) (j : Lane) : Prop :=
  15 * (x % place j) ≤ b * place j ∧ x / place j % 16 = z ∧ z ≤ b

instance (x b z : ℕ) (j : Lane) : Decidable (pack x b z j) := by
  unfold pack
  infer_instance

theorem add_pack {a b x y z t : ℕ} {j : Lane}
    (h : pack x a z j) (g : pack y b t j) (w : a+b < 15) :
    pack (x+y) (a+b) (z+t) j := by
  have pos : 0 < place j := Nat.two_pow_pos _
  obtain ⟨h1,h2,h3⟩ := h
  obtain ⟨g1,g2,g3⟩ := g
  have s := Nat.mul_lt_mul_of_pos_right w pos
  rw [Nat.add_mul] at s
  have nd : x % place j + y % place j < place j := by omega
  refine ⟨?_,?_,by omega⟩
  · rw [Nat.add_mod, Nat.mod_eq_of_lt nd,Nat.add_mul]
    omega
  · rw [Nat.add_div pos,ite_eq_right (not_le.mpr nd),add_zero,Nat.add_mod,h2,g2,
      Nat.mod_eq_of_lt (by omega : z+t < 16)]

set_option exponentiation.threshold 768 in
private theorem mask (n : ℕ) (h : high.testBit n) :
    ∃ j : Lane, n = 3 + 4*j.val := by
  have hn : n < 744 := by
    by_contra! c
    have v : high < 2^n :=
      lt_of_lt_of_le (by decide +kernel : high < 2^744) (Nat.pow_le_pow_right (by decide) c)
    rw [Nat.testBit_lt_two_pow v] at h
    contradiction
  have p : ∀ i : Fin 744, high.testBit i.val = true → i.val % 4 = 3 := by decide +kernel
  have q : n % 4 = 3 := p ⟨n,hn⟩ h
  exact ⟨⟨n/4,by omega⟩,by simp; omega⟩

theorem exists_high {x : ℕ} (h : hit x) :
    ∃ j : Lane, 8 ≤ x / place j % 16 := by
  obtain ⟨n,w⟩ : ∃ n, (x &&& high).testBit n = true := by
    by_contra! q
    have z : x &&& high = 0 := Nat.eq_of_testBit_eq (fun n => by
      have p := q n
      simp_all only [Nat.zero_testBit, Bool.not_eq_true])
    simp [hit,z] at h
  rw [Nat.testBit_and,Bool.and_eq_true] at w
  obtain ⟨j,rfl⟩ := mask _ w.2
  have a := w.1
  rw [← Nat.testBit_div_two_pow,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at a
  refine ⟨j,?_⟩
  unfold place
  norm_num at a
  omega

end
end ThreeWeight.General.Sieve32
