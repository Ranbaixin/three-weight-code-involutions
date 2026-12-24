module
public import Sieve32Bound
public import Tail32Count

/-! The exact outermost layer of every binary [32,10] code with a missed position. -/
@[expose] public section
namespace ThreeWeight.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

open Mass32 Bisect32

theorem tail (C : Space 32) (h : Family C) : Tail C := by
  intro i m y high
  let z := clear i (y+ones) + ones
  have hi : z i = 1 := by simp [z,ones]
  have eq : z + ones = clear i (y+ones) := by simp [z,add_assoc,Class32.cancelFun]
  have mask : puncture i z = puncture i y := by
    have p := congrArg (puncture i) eq
    rw [map_add,puncture_clear,map_add] at p
    exact add_right_cancel p
  have far : ∀ u : C.map (clear i), 11 ≤ wt (u.val + z) := by
    rintro ⟨_,x,hx,rfl⟩
    have t := high ⟨x,hx⟩
    change 11 ≤ wt (x + y) at t
    change 11 ≤ wt (clear i x + z)
    rw [wt_puncture i, Pi.add_apply,clear_self,zero_add,hi,ite_eq_right one_ne_zero,
      map_add,puncture_clear,mask]
    rw [wt_puncture i,map_add] at t
    split at t <;> omega
  have a := allowed_clear C h.1 h.2.1 i m
  have k := (rank_clear C h.1 i).trans h.2.1
  obtain ⟨⟨_,x,hx,rfl⟩,g⟩ := threshold _ a k i (zero_clear C i) z hi far
  refine ⟨⟨x,hx⟩,?_⟩
  change wt (clear i x + z + ones) ≤ 1 at g
  change wt (clear i (x + y + ones)) ≤ 1
  rwa [add_assoc,eq,← map_add,← add_assoc] at g

theorem outer (C : Space 32) (h : Family C) :
    (∀ y, distance C y ≤ distance C ones) ∧
    distance C ones = (if ZeroCol C then 12 else 11) ∧
    (∀ y, distance C y = distance C ones ↔ y + ones ∈ C ∨
      (¬ZeroCol C ∧ ∃ i : Fin 32, uncovered C i ∧ y + ones + unit i ∈ C)) ∧
    Nat.card {y : W // distance C y = distance C ones} =
      (if ZeroCol C then 1 else if Repeated C then 3 else 2) * 1024 :=
  ⟨(radius C h).1,(radius C h).2,farthest_iff C h (tail C h),farthest_card C h (tail C h)⟩

end
end ThreeWeight.General.Sieve32
