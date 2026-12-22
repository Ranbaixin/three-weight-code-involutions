module
public import FastWalsh
import Mathlib.Tactic.Ring

/-! Cache only the low five bits. Each of the 512 cached values is certified. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Twist Bias Finset
set_option maxHeartbeats 2600000

def block (c t a : ℕ) : ℤ :=
  ((c >>> (7*(a+t))) % 128 : ℕ) - (32 : ℤ)

def ValidBlocks (p c : ℕ) : Prop :=
  ∀ a : Fin 16, ∀ t : Fin 32, block c t.val (32*a.val)=coeff p t.val 5 (32*a.val)

def upper (c t : ℕ) : ℕ → ℕ → ℤ
  | 0, a => block c (t%32) a
  | n+1, a =>
    let f := upper c t n a
    let g := upper c t n (a + 2^(n+5))
    if t.testBit (n+5) then f-g else f+g

theorem low (p t a n : ℕ) (h : n ≤ 5) : coeff p (t%32) n a = coeff p t n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have k : (t%32).testBit n = t.testBit n := by
      rw [show 32=2^5 from rfl,Nat.testBit_mod_two_pow]
      simp [show n<5 by omega]
    conv => rhs; rw [coeff]
    rw [coeff,k,ih _ (by omega),ih _ (by omega)]

theorem upper_correct {p c : ℕ} (h : ValidBlocks p c) (t n a : ℕ)
    (b : a + 2^n ≤ 16) : upper c t n (32*a) = coeff p t (n+5) (32*a) := by
  induction n generalizing a with
  | zero => exact (h ⟨a,by simp at b; omega⟩ ⟨t%32,by omega⟩).trans (low _ _ _ _ (by decide))
  | succ n ih =>
    rw [pow_succ] at b
    rw [upper,show n+1+5=n+5+1 by omega,coeff,ih a (by omega)]
    have e : 32*a + 2^(n+5)=32*(a+2^n) := by rw [pow_add]; ring
    rw [e,ih _ (by omega)]

def shortHits (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => shortHits c n + mark8 (upper c n 4 0)

theorem short_correct {p c : ℕ} (h : ValidBlocks p c) (n : ℕ) :
    hits p n=shortHits c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hits,shortHits,ih]
    exact congrArg (fun v => shortHits c n + mark8 v) (upper_correct h n 4 0 (by decide)).symm

end ThreeWeight.Unrestricted.Four
