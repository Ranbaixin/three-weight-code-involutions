module
public import Sep32Rotation
public import Sep32Coset
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic.Group

/-! Reduction of a coordinate equivalence to a power of multiplication
on the nonzero positions. -/

@[expose] public section
namespace ThreeWeight.General.Sep32

private theorem conjugate {p : P} (hp : Carries D3 D5 p) :
    ∃ q : P, Carries D3 D5 q ∧ ∃ a : ℕ, a < 31 ∧ SemiconjBy q R (R^a) := by
  let G := isometries D3
  let r : G := ⟨R,stable3⟩
  let u : G := ⟨p * R * p⁻¹, (hp.trans stable5).trans hp.symm⟩
  have small : ¬ 31 * 31 ∣ Nat.card G := by
    intro h
    have h' : 31 * 31 ∣ Nat.card P := h.trans G.card_subgroup_dvd_card
    rw [Nat.card_perm, Nat.card_fin] at h'
    exact (by decide : ¬ 31 * 31 ∣ Nat.factorial 32) h'
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hr : orderOf r = 31 := by
    apply orderOf_eq_prime
    · exact Subtype.ext period
    intro h
    have h₁ : R 1 = 1 := congrArg (fun a : G => a.val 1) h
    exact (by decide : (2 : Fin 32) ≠ 1) h₁
  have hu : u ^ 31 = 1 := by
    apply Subtype.ext
    change (MulAut.conj p R) ^ 31 = 1
    rw [← map_pow, period, map_one]
  obtain ⟨g,a,ha,he⟩ := align small hr hu
  exact ⟨g.val⁻¹ * p, Carries.trans (Carries.symm g.property) hp,
    a, ha, by
      have h' := congrArg (fun b : G => b.val) he
      change g.val⁻¹ * (p * R * p⁻¹ * g.val) = R ^ a at h'
      change g.val⁻¹ * p * R = R ^ a * (g.val⁻¹ * p)
      rw [← h']
      group⟩

private theorem nonzero {p : P} {a : ℕ} (hs : SemiconjBy p R (R^a)) :
    p 1 ≠ 0 ∧ a ≠ 0 := by
  have h : p (R 1) = (R ^ a) (p 1) := congrArg (fun q : P => q 1) hs
  have ne : p (R 1) ≠ p 1 := p.injective.ne (by decide : (2 : Fin 32) ≠ 1)
  constructor
  · intro he
    have zero (n : ℕ) : (R ^ n) 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; rfl
    apply ne
    rw [h, he, zero]
  · intro he
    apply ne
    rw [h, he, pow_zero, Equiv.Perm.one_apply]

theorem normalize {p : P} (hp : Carries D3 D5 p) :
    ∃ (q : P) (a : Fin 31), Carries D3 D5 q ∧ a ≠ 0 ∧
      ∀ j : ℕ, q ((R ^ j) 1) = (R ^ (a.val * j)) 1 := by
  obtain ⟨v,hv,a,ha,hs⟩ := conjugate hp
  obtain ⟨hn,ha0⟩ := nonzero hs
  obtain ⟨k,hk⟩ := reaches (v 1) hn
  let q := (R ^ k)⁻¹ * v
  have hq : Carries D3 D5 q :=
    Carries.trans ((isometries D3).inv_mem ((isometries D3).pow_mem stable3 k)) hv
  have one : q 1 = 1 := by
    change (R ^ k).symm (v 1) = 1
    rw [← hk, Equiv.symm_apply_apply]
  have rel : SemiconjBy q R (R ^ a) := by
    have hc : Commute ((R ^ k)⁻¹) (R ^ a) := ((Commute.refl R).pow_pow k a).inv_left
    change ((R ^ k)⁻¹ * v) * R = R ^ a * ((R ^ k)⁻¹ * v)
    rw [mul_assoc, hs.eq, ← mul_assoc, hc.eq, mul_assoc]
  refine ⟨q, ⟨a,ha⟩, hq, fun e => ha0 (congrArg Fin.val e), ?_⟩
  intro j
  have eq : q ((R ^ j) 1) = ((R ^ a) ^ j) (q 1) :=
    congrArg (fun t : P => t 1) (rel.pow_right j)
  rw [eq, one, ← pow_mul]

end ThreeWeight.General.Sep32
