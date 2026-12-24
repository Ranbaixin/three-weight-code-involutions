module
public import Pad31Cycle
public import Sep32Coset
import Mathlib.Data.Nat.Prime.Factorial

/-! An elementary count for groups of order p k with k < p. -/
@[expose] public section
namespace ThreeWeight.General.CyclicMass
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem order_count {G : Type} [Group G] [Finite G] (p k : ℕ)
    (hp : p.Prime) (hk : k < p) (size : Nat.card G = p*k) :
    Nat.card {q : G // orderOf q = p} = p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := exists_prime_orderOf_dvd_card' p
    (show p ∣ Nat.card G by rw [size]; exact dvd_mul_right _ _)
  let H := Subgroup.zpowers r
  have n : Nat.card H = p := (Nat.card_zpowers r).trans hr
  have m : Nat.card (G ⧸ H) = k := by
    rw [← H.card_mul_index,H.index_eq_card,n] at size
    exact Nat.eq_of_mul_eq_mul_left hp.pos size
  have into (q : G) (hq : orderOf q = p) : q ∈ H := by
    let ψ := MulAction.toPermHom G (G ⧸ H)
    have a : orderOf (ψ q) ∣ p := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← map_pow,← hq,pow_orderOf_eq_one,map_one]
    have b := orderOf_dvd_natCard (ψ q)
    rw [Nat.card_perm,m] at b
    have t : orderOf (ψ q) = 1 := by
      rcases (Nat.dvd_prime hp).mp a with e|e
      · exact e
      rw [e] at b
      exact False.elim ((Nat.not_le_of_lt hk) ((hp.dvd_factorial).mp b))
    have eq := DFunLike.congr_fun (orderOf_eq_one_iff.mp t)
      ((1 : G) : G ⧸ H)
    change ((q * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) at eq
    simpa using (QuotientGroup.eq.mp eq.symm)
  have back (x : H) (h : x ≠ 1) : orderOf x.val = p := by
    rw [Subgroup.orderOf_coe x]
    exact orderOf_eq_prime (by rw [← n]; exact pow_card_eq_one') h
  let f : {x : H // x ≠ 1} → {q : G // orderOf q = p} :=
    fun x => ⟨x.val.val,back x.val x.property⟩
  have inj : Function.Injective f := by
    intro x y t
    exact Subtype.ext (Subtype.ext (congrArg (fun q : {q : G // orderOf q = p} => q.val) t))
  have sur : Function.Surjective f := by
    rintro ⟨q,hq⟩
    let a : H := ⟨q,into q hq⟩
    have ha : a ≠ 1 := by
      intro e
      exact (orderOf_eq_prime_iff.mp hq).2 (congrArg (fun t : H => t.val) e)
    exact ⟨⟨a,ha⟩,rfl⟩
  let : Fintype H := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩), Nat.card_eq_fintype_card]
  have e := Fintype.card_subtype_compl (fun x : H => x = 1)
  rw [← Nat.card_eq_fintype_card (α := ↥H), n] at e
  simpa using e

end
end ThreeWeight.General.CyclicMass
