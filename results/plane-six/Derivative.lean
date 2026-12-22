module
public import Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
namespace Low
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {G : Type} [AddCommGroup G]
def bit (a : Bool) : ℤ := if a then 1 else 0
def wt (H : Finset G) (f : G → Bool) := ∑ x ∈ H, bit (f x)
def D (f : G → Bool) (u x : G) := xor (f x) (f (x+u))
def tr (f : G → Bool) (u x : G) := f (u+x)
def closed (H : Finset G) := 0 ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, x+y ∈ H
def quad (f : G → Bool) := ∀ u v x y, D (D f u) v x = D (D f u) v y
def cube (f : G → Bool) := ∀ u, quad (D f u)
def Per (H : Finset G) (f : G → Bool) := H.filter (fun u => ∀ x ∈ H, f (x+u) = f x)
omit [AddCommGroup G] in
theorem positive (H : Finset G) (f : G → Bool) : 0 ≤ wt H f :=
  sum_nonneg fun _ _ => by unfold bit; split <;> decide
omit [AddCommGroup G] in
theorem zero (H : Finset G) (f : G → Bool) :
    wt H f = 0 ↔ ∀ x ∈ H, f x = false := by
  unfold wt
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => by unfold bit; split <;> decide)]
  simp [bit]
theorem per (H : Finset G) (f : G → Bool) (u : G) (h : u ∈ H) :
    u ∈ Per H f ↔ wt H (D f u) = 0 := by
  rw [zero, Per, mem_filter, and_iff_right h]
  exact forall_congr' fun x => forall_congr' fun _ => (by decide : ∀ a b : Bool, b = a ↔ xor a b = false) (f x) (f (x+u))
theorem perClosed (H : Finset G) (hc : closed H) (f : G → Bool) : closed (Per H f) := by
  refine ⟨by simp [Per,hc.1],?_⟩
  intro x a y b
  obtain ⟨i,j⟩ := mem_filter.mp a
  obtain ⟨k,l⟩ := mem_filter.mp b
  exact mem_filter.mpr ⟨hc.2 _ i _ k,fun z hz => by rw [← add_assoc,l _ (hc.2 _ hz _ i),j _ hz]⟩

variable (e : ∀ x : G, x+x=0)
include e

theorem inv (x y : G) : x+y+y=x := by rw [add_assoc,e,add_zero]
theorem shift (H : Finset G) (hc : closed H) (g : G → ℤ) (a : G) (ha : a ∈ H) :
    ∑ x ∈ H, g (x+a) = ∑ x ∈ H, g x :=
  sum_nbij' (fun x => x+a) (fun x => x+a) (fun _ h => hc.2 _ h _ ha)
    (fun _ h => hc.2 _ h _ ha) (fun x _ => inv e x a) (fun x _ => inv e x a) (fun _ _ => rfl)

theorem avg (H : Finset G) (hc : closed H) (f g : G → Bool) :
    (∑ u ∈ H, wt H (fun x => xor (f x) (g (x+u)))) =
      H.card * (wt H f + wt H g) - 2 * wt H f * wt H g := by
  have bx : ∀ a b, bit (xor a b) = bit a + bit b - 2 * bit a * bit b := by decide
  unfold wt
  rw [sum_comm]
  have row (x) (hx : x ∈ H) : ∑ u ∈ H, bit (g (x+u)) = ∑ u ∈ H, bit (g u) := by
    simpa only [add_comm] using shift e H hc (fun y => bit (g y)) x hx
  simp only [bx,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [sum_congr (s₂:=H) rfl row]
  have aux : ∑ x ∈ H, 2 * bit (f x) * (∑ u ∈ H, bit (g (x+u))) =
      ∑ x ∈ H, 2 * bit (f x) * (∑ u ∈ H, bit (g u)) :=
    sum_congr rfl fun x hx => by rw [row x hx]
  rw [aux,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul]
  ring

theorem dbl (H : Finset G) (hc : closed H) (f : G → Bool) (u : G) (hu : u ∈ H) :
    wt H (D f u) ≤ 2 * wt H f := by
  have a : ∀ x y, bit (xor x y) ≤ bit x + bit y := by decide
  have t := sum_le_sum (s:=H) (fun x _ => a (f x) (f (x+u)))
  rw [sum_add_distrib,shift e H hc (fun x => bit (f x)) u hu] at t
  simpa only [wt,D,two_mul] using t

theorem affine (H : Finset G) (hc : closed H) (f : G → Bool)
    (a : ∀ u x y, D f u x = D f u y) (p : wt H f ≠ 0) (q : wt H f < H.card) :
    2 * wt H f = H.card := by
  obtain ⟨u,hu,eu⟩ : ∃ u ∈ H, f u ≠ f 0 := by
    by_contra! h
    have r : wt H f = ∑ _ ∈ H, bit (f 0) := sum_congr rfl fun x hx => by rw [h x hx]
    cases z : f 0 <;> simp [z,bit] at r <;> omega
  have l := shift e H hc (fun x => bit (f x)) u hu
  have eq : (∑ x ∈ H, (bit (f x) + bit (f (x+u)))) = ∑ _ ∈ H, (1:ℤ) := by
    apply sum_congr rfl
    intro x _
    have m := a u x 0
    simp only [D,zero_add] at m
    exact (by decide : ∀ i j k l : Bool, k ≠ l → xor i j = xor l k → bit i + bit j = 1) _ _ _ _ eu m
  rw [sum_add_distrib,l,sum_const,nsmul_eq_mul] at eq
  unfold wt
  omega
end
end Low
