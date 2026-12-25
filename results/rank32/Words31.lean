module
public import Coset31
import Mathlib.Tactic.Linarith

/-! Coordinate identities used for the heavy words of a length-31 code. -/
@[expose] public section
namespace ThreeWeight.General.Base31
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {n : ℕ}

def inside (x : Bits n) := univ.filter fun i => x i ≠ 0
def missed (x : Bits n) := univ.filter fun i => x i = 0

theorem size_inside (x : Bits n) : (inside x).card = wt x := rfl

theorem size_missed (x : Bits n) : (missed x).card + wt x = n := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => x i = 0)
  rw [card_univ,Fintype.card_fin] at h
  exact h

theorem wt_self_add (x y : Bits n) :
    wt x + wt y + wt (x+y) ≤ 2*n := by
  have t : 2*n = ∑ _i : Fin n, 2 := by simp [Nat.mul_comm]
  rw [t]
  simp only [wt,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact (by decide : ∀ a b : ZMod 2, (if a ≠ 0 then 1 else 0) +
    (if b ≠ 0 then 1 else 0) + (if a+b ≠ 0 then 1 else 0) ≤ 2) _ _

theorem amp_eq (x y : Bits n) :
    amp (inside x) y = (wt (y+x) : ℤ) - wt y := by
  simp only [amp,inside,sum_filter,wt,card_filter,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  exact (by decide : ∀ a b : ZMod 2, (if b ≠ 0 then chi a else 0) =
    (if a + b ≠ 0 then 1 else 0 : ℤ) - (if a ≠ 0 then 1 else 0)) _ _

variable {C : Space n}
theorem plus_self (x : C) : x + x = 0 := by
  apply Subtype.ext
  funext i
  exact (by decide : ∀ a : ZMod 2, a+a = 0) (x.val i)

theorem twice (y x : C) : y + x + x = y := by rw [add_assoc,plus_self,add_zero]

theorem sum_ne {x y : C} (h : x ≠ y) : x + y ≠ 0 := by
  intro e
  have t := twice x y
  rw [e,zero_add] at t
  exact h t.symm

def short (x : C) := avoid C (missed x.val)

theorem in_short {x y : C} :
    y ∈ short x ↔ ∀ i, x.val i = 0 → y.val i = 0 := by
  simp [short,mem_avoid,missed]

theorem self_short (x : C) : x ∈ short x := in_short.mpr fun _ h => h

theorem short_rank (x : C) :
    Module.finrank (ZMod 2) C + wt x.val ≤ Module.finrank (ZMod 2) (short x) + n := by
  have t := avoid_rank C (missed x.val)
  have z := size_missed x.val
  unfold short
  omega

theorem paired (x y : C) :
    wt y.val + wt (y+x).val = wt x.val +
      2 * ((missed x.val).filter fun i => y.val i ≠ 0).card := by
  simp only [missed,wt,card_filter,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact (by decide : ∀ a b : ZMod 2, (if a ≠ 0 then 1 else 0) +
      (if a + b ≠ 0 then 1 else 0) = (if b ≠ 0 then 1 else 0) +
      2 * (if b = 0 then (if a ≠ 0 then 1 else 0) else 0)) _ _

theorem paired_short (x y : C) (hy : y ∈ short x) :
    wt y.val + wt (y+x).val = wt x.val := by
  have e : (missed x.val).filter (fun i => y.val i ≠ 0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact h2 (in_short.mp hy i (mem_filter.mp h1).2)
  rw [paired,e,card_empty,mul_zero,add_zero]

theorem size_rank (x : C) [Fintype (short x)] :
    Fintype.card (short x) = 2^Module.finrank (ZMod 2) (short x) := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]

/-- When the restricted code has full rank, get a lift of a single unit vector. -/
theorem unit_lift (x : C) (h : Module.finrank (ZMod 2) (short x) +
    (missed x.val).card = Module.finrank (ZMod 2) C) (hpos : 0 < (missed x.val).card) :
    ∃ v : C, ((missed x.val).filter fun i => v.val i ≠ 0).card = 1 := by
  let S := missed x.val
  let f := obs C S
  have eq : Module.finrank (ZMod 2) f.range = Module.finrank (ZMod 2) (S → ZMod 2) := by
    have a := f.finrank_range_add_finrank_ker
    change Module.finrank (ZMod 2) f.ker + S.card = _ at h
    rw [Module.finrank_pi,Fintype.card_coe]
    omega
  have full := Submodule.eq_top_of_finrank_eq eq
  obtain ⟨i,hi⟩ := card_pos.mp hpos
  obtain ⟨v,hv⟩ := LinearMap.range_eq_top.mp full
    (fun j : S => if j.val = i then 1 else 0)
  have e : S.filter (fun j => v.val j ≠ 0) = {i} := by
    ext j
    rw [mem_filter,mem_singleton]
    by_cases hj : j ∈ S
    · have t : v.val j = if j = i then 1 else 0 := congrFun hv ⟨j,hj⟩
      rw [t]
      by_cases hji : j = i
      · rw [ite_eq_left hji]
        exact iff_of_true ⟨hj, one_ne_zero⟩ hji
      · rw [ite_eq_right hji]
        exact iff_of_false (fun z => z.2 rfl) hji
    · exact ⟨fun h' => False.elim (hj h'.1),fun t => False.elim (hj (t.symm ▸ hi))⟩
  refine ⟨v,?_⟩
  change (S.filter fun j => v.val j ≠ 0).card = 1
  rw [e,card_singleton]

end
end ThreeWeight.General.Base31
