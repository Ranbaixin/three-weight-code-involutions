module
public import Sieve32Bound
public import Radius31

/-! The two highest distance layers of every optimal length-31 code. -/
@[expose] public section
namespace ThreeWeight.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

open Distance31 Pad31 Mass32
open Class32 (cancelFun)

variable {C : Space 31} (hd : Distance31.far C) (hk : Module.finrank B C = 10)

include hd hk in
theorem last_pair (y : Distance31.Word) :
    (∀ x : C, 10 ≤ wt (x.val+y)) ↔ ∃ x : C, wt (x.val+anti y) ≤ 1 := by
  let z := padWord (anti y) + ones
  have hw := (allowed_pad C).mpr (Base31.forced C hd hk)
  have hi : z (Fin.last 31) = 1 := by simp only [z,Pi.add_apply,pad_last,zero_add,ones]
  have eq (x : C) : wt ((padEquiv C x).val + z) = wt (x.val+y) + 1 := by
    rw [padEquiv_val]
    unfold z
    rw [← add_assoc,← map_add]
    have a := wt_flip (padWord (x.val+anti y))
    rw [weight_pad] at a
    have b := add_anti x.val y
    omega
  have anti_eq (x : C) : wt ((padEquiv C x).val + (z+ones)) = wt (x.val+anti y) := by
    unfold z
    rw [padEquiv_val,add_assoc _ ones,cancelFun,add_zero,← map_add,weight_pad]
  have p := bound _ hw ((finrank_pad C).trans hk) _ (zero_last C) _ hi
  rw [Deep32.dist_ge] at p
  constructor
  · intro h
    have a := p.mp (by
      intro u
      obtain ⟨x,rfl⟩ := (padEquiv C).surjective u
      rw [eq]
      exact Nat.succ_le_succ (h x))
    obtain ⟨u,b⟩ := nearest (pad C) (z+ones)
    obtain ⟨x,rfl⟩ := (padEquiv C).surjective u
    rw [anti_eq] at b
    exact ⟨x,b.le.trans a⟩
  · rintro ⟨x,h⟩ u
    rw [← anti_eq] at h
    have a := p.mpr ((distance_le _ _ _).trans h) (padEquiv C u)
    rw [eq] at a
    omega

def Ten (C : Space 31) (y : Distance31.Word) :=
  (∀ x : C, 10 ≤ wt (x.val+y)) ∧ ∃ x : C, wt (x.val+y) = 10

def single31 (i : Fin 31) : Distance31.Word := fun j => if j = i then 1 else 0

theorem weight_singleton (i : Fin 31) : wt (single31 i) = 1 := by
  have eq : Base31.inside (single31 i) = {i} := by
    ext j
    simp [Base31.inside,single31]
  rw [← Base31.size_inside,eq,card_singleton]

theorem wt_eq_one (x : Distance31.Word) : wt x = 1 ↔ ∃ i, x = single31 i := by
  refine ⟨fun h => ?_,by rintro ⟨i,rfl⟩; exact weight_singleton i⟩
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (Base31.inside x).card = 1 from h)
  refine ⟨i,?_⟩
  funext j
  have t : x j ≠ 0 ↔ j = i := by
    simpa only [Base31.inside,mem_filter,mem_univ,true_and,mem_singleton] using
      (show j ∈ Base31.inside x ↔ j ∈ ({i} : Finset _) by rw [hi])
  rcases Class32.bit (x j) with b|b <;> simp_all [single31]

theorem small (x y : Distance31.Word) : wt (x+y) ≤ wt x + wt y := by
  simp only [wt,card_filter,← sum_add_distrib,Pi.add_apply]
  exact sum_le_sum (fun i _ => (by decide : ∀ a b : ZMod 2,
    (if a+b ≠ 0 then (1:ℕ) else 0) ≤ (if a ≠ 0 then 1 else 0) +
      (if b ≠ 0 then 1 else 0)) (x i) (y i))

include hd hk in
theorem ten_iff (y : Distance31.Word) : Ten C y ↔ ∃ x : C, wt (x.val+anti y) = 1 := by
  constructor
  · rintro ⟨a,b,hb⟩
    obtain ⟨x,t⟩ := (last_pair hd hk y).mp a
    refine ⟨x,?_⟩
    by_contra! ne
    have z : x.val + anti y = 0 := by
      funext i
      by_contra bad
      have p : 0 < (Base31.inside (x.val+anti y)).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
      rw [Base31.size_inside] at p
      omega
    have u : x.val = anti y := funext fun i => (Class32.sumzero _ _).mp (congrFun z i)
    have := (deepest_iff hd hk y).mpr (u ▸ x.property) b
    omega
  · rintro ⟨x,t⟩
    have a := (last_pair hd hk y).mpr ⟨x,t.le⟩
    refine ⟨a,?_⟩
    by_contra! no
    have n := (deepest_iff hd hk y).mp (fun z => by have := a z; have := no z; omega)
    have m : x.val+anti y ∈ C := C.add_mem x.property n
    have h := hd ⟨_,m⟩ (fun e => by
      have r : x.val+anti y = 0 := congrArg (fun v : C => v.val) e
      rw [r] at t
      simp [wt] at t)
    change 12 ≤ wt (x.val+anti y) at h
    omega

end
end ThreeWeight.General.Sieve32
