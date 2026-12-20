module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic

/- A collision in a nonnegative additive table forces a sparse support. -/
@[expose] public section
namespace ThreeWeight
open Finset

theorem additive_collision {n m : ℕ} (N : Fin n → Fin m → ℕ)
    (r : Fin n) (s : Fin m) (double : N r s = 2)
    (unique : ∀ a b, (a ≠ r ∨ b ≠ s) → N a b ≤ 1)
    (mixed : ∀ a b, N a b + N r s = N a s + N r b) :
    (∑ a, ∑ b, N a b) ≤ n + m := by
  have h (a : Fin n) (b : Fin m) :
      N a b ≤ (if a = r then 1 else 0) + (if b = s then 1 else 0) := by
    by_cases i : a = r
    · subst a
      by_cases j : b = s
      · subst b
        simp [double]
      · simpa [j] using unique r b (.inr j)
    by_cases j : b = s
    · subst b
      simpa [i] using unique a s (.inl i)
    have u := unique a s (.inl i)
    have v := unique r b (.inr j)
    have w := mixed a b
    rw [ite_eq_right i, ite_eq_right j]
    omega
  refine le_trans (sum_le_sum fun a _ => sum_le_sum fun b _ => h a b) ?_
  simp [sum_add_distrib, Nat.add_comm]

theorem projection_impossible (N : Fin 8 → Fin 8 → ℕ)
    (r s : Fin 8) (double : N r s = 2)
    (unique : ∀ a b, (a ≠ r ∨ b ≠ s) → N a b ≤ 1)
    (mixed : ∀ a b, N a b + N r s = N a s + N r b)
    (total : (∑ a, ∑ b, N a b) = 48) : False := by
  have h := additive_collision N r s double unique mixed
  omega
end ThreeWeight
