module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Pi

/-! A separate reduction of two three-weight existence questions to ordinary
code-distance upper bounds. The upper bounds are explicit premises. -/

@[expose] public section
namespace AdjoinOnes
open Finset Submodule
open scoped Pointwise

abbrev Word (n : ℕ) := Fin n → ZMod 2
abbrev Code (n : ℕ) := Submodule (ZMod 2) (Word n)
def wt {n : ℕ} (x : Word n) := (univ.filter fun i => x i ≠ 0).card

private theorem complement {n : ℕ} (x : Word n) : wt x + wt (x + 1) = n := by
  have bit : ∀ a : ZMod 2, a + 1 ≠ 0 ↔ ¬ a ≠ 0 := by decide
  have hf : (univ.filter fun i => (x+1) i ≠ 0) = univ.filter fun i => ¬x i ≠ 0 := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.one_apply, bit]
  simpa only [wt, hf, card_univ, Fintype.card_fin] using
    (card_filter_add_card_filter_not (s := univ) (fun i => x i ≠ 0))

/-- Adjoining the all-one vector raises the dimension by one and preserves
the distance lower bound when the nonzero weights lie between d and n-d. -/
theorem augment {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hle : d ≤ n) (C : Code n)
    (weights : ∀ x ∈ C, x ≠ 0 → d ≤ wt x ∧ wt x + d ≤ n) :
    ∃ D : Code n, Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) C + 1 ∧
      ∀ x ∈ D, x ≠ 0 → d ≤ wt x := by
  have w1 : wt (1 : Word n) = n := by simp [wt]
  have nz : (1 : Word n) ≠ 0 := by
    intro h
    have bad := congrFun h ⟨0, hn⟩
    exact one_ne_zero (show (1 : ZMod 2) = 0 from bad)
  have outside : (1 : Word n) ∉ C := by
    intro h
    have hh := (weights 1 h nz).2
    omega
  let L := span (ZMod 2) ({1} : Set (Word n))
  refine ⟨C ⊔ L, ?_, ?_⟩
  · have disj : Disjoint C L := disjoint_span_singleton_of_notMem outside
    have h := C.finrank_sup_add_finrank_inf_eq L
    rw [disj.eq_bot, finrank_bot, add_zero] at h
    simpa [L, finrank_span_singleton nz] using h
  · rintro _ hx hne
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
    have scalar : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases scalar a with rfl | rfl
    · simp only [zero_smul, add_zero] at hne ⊢
      exact (weights y hy hne).1
    · simp only [one_smul]
      by_cases h : y = 0
      · simpa [h, w1] using hle
      · have hw := (weights y hy h).2
        have hc := complement y
        omega

def OrdinaryUpper (n k u : ℕ) : Prop :=
  ∀ D : Code n, Module.finrank (ZMod 2) D = k → ∃ x ∈ D, x ≠ 0 ∧ wt x ≤ u

private theorem exclude {n d u : ℕ} (hn : 0 < n) (hd : 0 < d) (hle : d ≤ n) (gap : u < d)
    (ub : OrdinaryUpper n 11 u) (C : Code n) (dim : Module.finrank (ZMod 2) C = 10)
    (weights : ∀ x ∈ C, x ≠ 0 → d ≤ wt x ∧ wt x + d ≤ n) : False := by
  obtain ⟨D, hD, lower⟩ := augment hn hd hle C weights
  obtain ⟨x, hx, nz, small⟩ := ub D (by omega)
  have := lower x hx nz
  omega

theorem exclude40 (ub : OrdinaryUpper 40 11 15) (C : Code 40)
    (dim : Module.finrank (ZMod 2) C = 10)
    (weights : ∀ x ∈ C, x ≠ 0 → wt x = 16 ∨ wt x = 20 ∨ wt x = 24) : False := by
  apply exclude (d := 16) (by decide) (by decide) (by decide) (by decide) ub C dim
  intro x hx h
  rcases weights x hx h with e | e | e <;> omega

theorem exclude64 (ub : OrdinaryUpper 64 11 27) (C : Code 64)
    (dim : Module.finrank (ZMod 2) C = 10)
    (weights : ∀ x ∈ C, x ≠ 0 → wt x = 28 ∨ wt x = 32 ∨ wt x = 36) : False := by
  apply exclude (d := 28) (by decide) (by decide) (by decide) (by decide) ub C dim
  intro x hx h
  rcases weights x hx h with e | e | e <;> omega

end AdjoinOnes
