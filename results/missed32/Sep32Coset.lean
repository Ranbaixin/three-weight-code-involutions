module
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.QuotientGroup

/-! A coset fixed point when the largest prime power dividing the group order is p. -/

@[expose] public section
namespace ThreeWeight.General.Sep32

open Equiv
open scoped Classical

private theorem fixed {p : ℕ} [hp : Fact p.Prime] {α : Type} [Finite α]
    {σ : Perm α} (h : σ ^ p = 1) (nd : ¬p ∣ Nat.card α) : ∃ x, σ x = x := by
  let := Fintype.ofFinite α
  by_contra! hmove
  have H : σ.support = Finset.univ := by
    ext x
    simp [hmove x]
  apply nd
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← H, ← Equiv.Perm.sum_cycleType]
  exact Multiset.dvd_sum fun n hn => (Equiv.Perm.pow_prime_eq_one_iff.mp h n hn) ▸ dvd_rfl

/-- Two elements of order p can be aligned up to a choice of generator when
the group order is not divisible by p². The second element need only have
order dividing p. -/
theorem align {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (small : ¬ p*p ∣ Nat.card G) {r q : G} (hr : orderOf r = p) (hq : q ^ p = 1) :
    ∃ (g : G) (a : ℕ), a < p ∧ g⁻¹ * (q * g) = r ^ a := by
  let H := Subgroup.zpowers r
  have index : ¬ p ∣ Nat.card (G ⧸ H) := by
    intro h
    apply small
    have eq : Nat.card H = p := (Nat.card_zpowers r).trans hr
    rw [← H.card_mul_index, H.index_eq_card, eq]
    exact mul_dvd_mul dvd_rfl h
  let ψ := MulAction.toPermHom G (G ⧸ H)
  have hψ : ψ q ^ p = 1 := by rw [← map_pow, hq, map_one]
  obtain ⟨ξ,hξ⟩ := fixed hψ index
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective ξ
  have hg : g⁻¹ * (q * g) ∈ H := QuotientGroup.eq.mp hξ.symm
  have hmem := mem_zpowers_iff_mem_range_orderOf.mp hg
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hmem
  exact ⟨g,a,hr ▸ Finset.mem_range.mp ha,he.symm⟩

end ThreeWeight.General.Sep32
