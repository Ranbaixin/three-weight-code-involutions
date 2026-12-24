module
public import Peer32Walk
public import Peer32Linear

/-! Alternating between parent types realizes exactly the affine orbit. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32 Hyper32

open Relation Group32
variable {A D E : Space 32} {p q : P}

def loops : Subgroup P where
  carrier := {p | ReflTransGen Across D3 (acted D3 p)}
  one_mem' := by change ReflTransGen Across D3 (acted D3 1); rw [acted_id]
  mul_mem' := by
    intro p q hp hq
    change ReflTransGen Across D3 (acted D3 (p*q))
    change ReflTransGen Across D3 (acted D3 q) at hq
    rw [acted_mul]
    exact hq.trans (reach_move hp q)
  inv_mem' := by
    intro p hp
    have m := reach_move (reach_swap hp) p⁻¹
    rw [← acted_mul,mul_inv_cancel,acted_id] at m
    exact m

theorem forward : affine ≤ loops := by
  apply affine_bound
  · intro p hp
    change ReflTransGen Across D3 (acted D3 p)
    rw [fixed (show Carries D3 D3 p from hp)]
  · intro p hp
    let q := matchPerm⁻¹ * p * matchPerm
    have move := (across_start.map q).flip
    have fix : acted (acted D5 matchPerm) q = acted D5 matchPerm := by
      rw [← acted_mul]
      have e : matchPerm * q = p * matchPerm := by
        unfold q
        rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
      rw [e,acted_mul,fixed (show Carries D5 D5 p from hp)]
    rw [fix] at move
    exact ReflTransGen.tail (.single across_start) move

theorem reach_five : ReflTransGen Across D3 D5 := by
  have t : ReflTransGen Across D3 (acted D3 matchPerm⁻¹) :=
    forward (affine.inv_mem match_mem)
  have m := across_start.map matchPerm⁻¹
  rw [← acted_mul,mul_inv_cancel,acted_id] at m
  exact t.tail m

def Standard (D : Space 32) := D = D3 ∨ D = D5

def orbit (A D : Space 32) := ∃ p ∈ affine, Carries A D p

def basePart (D : Space 32) := orbit D3 D ∨ orbit D5 D

theorem orbit.of_id (D : Space 32) : orbit D D :=
  ⟨1,affine.one_mem,by simpa only [acted_id] using act D 1⟩

theorem orbit.equiv (a : orbit A D) : Equivalent A D := by
  obtain ⟨_,_,h⟩ := a
  exact same h

theorem standard_affine (s : Standard A) : isometries A ≤ affine := by
  rcases s with rfl|rfl
  · exact in_affine
  · rw [← common_group card3 card5]
    exact in_affine

theorem orbit.member (a : orbit A D) (s : Standard A) (g : Carries A D p) : p ∈ affine := by
  obtain ⟨q,hq,f⟩ := a
  have m : p * q⁻¹ ∈ affine := standard_affine s (g.trans f.symm)
  simpa using affine.mul_mem m hq

theorem bridge_35 (d : Equivalent D D3) (h : Across D E) : Equivalent E D5 := by
  rcases h.1.2.1.cases with g|g
  · exact (h.2 (d.trans g.symm)).elim
  · exact g

theorem bridge_53 (d : Equivalent D D5) (h : Across D E) : Equivalent E D3 := by
  rcases h.1.2.1.cases with g|g
  · exact g
  · exact (h.2 (d.trans g.symm)).elim

theorem step_part (a : basePart D) (h : Across D E) : basePart E := by
  rcases a with a|a
  · have d := a.equiv.symm
    obtain ⟨p,hp,hq⟩ := shared_parent h.1 d (bridge_35 d h)
    exact .inr ⟨_,affine.mul_mem match_mem (a.member (.inl rfl) hp),hq⟩
  · have d := a.equiv.symm
    obtain ⟨p,hp,hq⟩ := shared_parent h.1.flip (bridge_53 d h) d
    have m := affine.mul_mem (affine.inv_mem match_mem) (a.member (.inr rfl) hq)
    exact .inl ⟨p,by simpa using m,hp⟩

theorem component_base : ReflTransGen Across D3 D ↔ basePart D := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl (.of_id _)
    | tail _ s ih => exact step_part ih s
  · rintro (⟨p,hp,h⟩|⟨p,hp,h⟩)
    · rw [← fixed h]
      exact forward hp
    · rw [← fixed h]
      have r : ReflTransGen Across D3 (acted D3 p) := forward hp
      exact r.trans (reach_move reach_five p)

theorem loops_iff (p : P) :
    ReflTransGen Across D3 (acted D3 p) ↔ p ∈ affine := by
  refine ⟨fun h => ?_,fun hp => forward hp⟩
  rcases component_base.mp h with r|r
  · exact r.member (.inl rfl) (act D3 p)
  · exact (inequivalent ((same (act D3 p)).trans r.equiv.symm)).elim

end
end ThreeWeight.General.Peer32
