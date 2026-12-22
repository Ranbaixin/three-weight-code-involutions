module
public import Alignment
import all Moments
import Mathlib.Tactic.Ring

/-! Simultaneous coordinates for all three nonexceptional cosets. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Eight
open Finset Bias Slice
open scoped Classical
set_option maxHeartbeats 2700000

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
variable {g : V → ℤ} {a b l : Frequency} {u p q x : V}

structure Frame (g : V → ℤ) (u : V) {a b l : Frequency}
    (e : X × Y ≃+ subgroup a b l) (p q : V)
    (A : X → ℤ) (B : Y → ℤ) (C : X → ℤ) (D : Y → ℤ) : Prop where
  basis : BasisOK a b l u p q
  chA : NontrivialSign A
  chB : NontrivialSign B
  chC : NontrivialSign C
  chD : NontrivialSign D
  sep : A ≠ C ∧ B ≠ D
  main : ∀ i j, g (p+embed e (i,j)) = first i j
  side : ∀ i j, g (q+embed e (i,j)) = mixed A B i j
  last : ∀ i j, g (p+q+embed e (i,j)) = mixed C D i j

theorem shift_ok (s : Spectrum g) (d : PlaneData g u a b) (z : V)
    (nz : tag a b z ≠ 0) (k : Slice.Bit) : g (z+k • u) = g z := by
  rcases bit_cases k with rfl|rfl
  · simp
  have t := toggle s d z
  rw [ite_eq_right nz] at t
  rw [one_smul]; omega

theorem separates (e : X × Y ≃+ subgroup a b l) {z : X} {w : Y}
    (h : ∀ i j, Ch i → Ch j → i z * j w = 1) : (z,w) = (0,0) := by
  have zz : embed e (z,w) = 0 := by
    funext t
    let f (x : X) := bitSign (embed e (x,0) t)
    let k (y : Y) := bitSign (embed e (0,y) t)
    have hf : Ch f := by
      refine ⟨fun x => (by decide : ∀ i, bitSign i = 1 ∨ bitSign i = -1) _,?_⟩
      intro i j
      have eq : (i+j,(0:Y)) = (i,0)+(j,0) := by simp
      simp only [f,eq,map_add,Pi.add_apply]
      exact sign_add _ _
    have hk : Ch k := by
      refine ⟨fun x => (by decide : ∀ i, bitSign i = 1 ∨ bitSign i = -1) _,?_⟩
      intro i j
      have eq : ((0:X),i+j) = (0,i)+(0,j) := by simp
      simp only [k,eq,map_add,Pi.add_apply]
      exact sign_add _ _
    have v : bitSign (embed e (z,w) t) = 1 := by
      rw [show (z,w) = (z,0)+(0,w) by simp,map_add,Pi.add_apply]
      exact (sign_add _ _).trans (h f k hf hk)
    exact (by decide : ∀ a, bitSign a = 1 → a = 0) _ v
  exact (map_eq_zero_iff e e.injective).mp (Subtype.ext zz)

variable [Fintype X] [Fintype Y]

theorem fit_last (s : Spectrum g) (plane : PlaneData g u a b)
    (n : Fintype.card X = 8) (m : Fintype.card Y = 8) (e : X × Y ≃+ subgroup a b l)
    (h : BasisOK a b l u p q)
    {A C : X → ℤ} {B D : Y → ℤ}
    (ha : NontrivialSign A) (hb : NontrivialSign B)
    (hc : NontrivialSign C) (hd : NontrivialSign D)
    (main : ∀ i j, g (p+embed e (i,j)) = first i j)
    (side : ∀ i j, g (q+embed e (i,j)) = mixed A B i j)
    {v : V} (hv : tag a b v = tag a b (p+q))
    (last : ∀ i j, g (v+embed e (i,j)) = mixed C D i j) :
    Frame g u e p q A B C D := by
  let r (z : X) (w : Y) := g (p+q+embed e (z,w))
  have val : Valid (mixed A B) r := by
    intro i j ci cj
    have t := constrain s plane e h n m ci cj
    simp only [main,side] at t
    exact t
  obtain ⟨⟨z,w⟩,k,vk⟩ := fibre e h hv
  have tr (i : X) (j : Y) : r (z+i) (w+j) = mixed C D i j := by
    have nz : tag a b (p+q+embed e (z+i,w+j)) ≠ 0 := by
      rw [tag_add,embed_tag,add_zero,tag_add]
      exact tag_indep _ _ h.np h.nq h.npq
    rw [← last,vk,add_right_comm _ (k • u),add_assoc (p+q),← map_add,Prod.mk_add_mk]
    exact (shift_ok s plane _ nz _).symm
  have eq := separates (z:=z) (w:=w) e (fun _ _ ci cj => aligned n m ha hb hc hd val tr ci cj)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  simp only [zero_add] at tr
  have f : r = mixed C D := funext fun i => funext (tr i)
  rw [f] at val
  exact ⟨h,ha,hb,hc,hd,different n m ha hb hc hd val,main,side,tr⟩

end ThreeWeight.Unrestricted.Eight
