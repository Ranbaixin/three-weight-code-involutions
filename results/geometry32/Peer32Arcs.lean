module
public import Peer32Mirror

/-! Every ordered cross-type edge can be taken to any other by a graph automorphism. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32 Hyper32

open Group32 Relation
variable {A B D E U V : Space 32}

/-- Transport of ordered pairs by automorphisms of the cross-type graph. -/
def Along (D E U V : Space 32) : Prop :=
  ∃ f : Equiv.Perm (Space 32), f D = U ∧ f E = V ∧
    ∀ X Y, Across X Y ↔ Across (f X) (f Y)

theorem Along.flip (h : Along D E U V) : Along E D V U := by
  obtain ⟨f,d,e,a⟩ := h
  exact ⟨f,e,d,a⟩

theorem Along.symm (h : Along D E U V) : Along U V D E := by
  obtain ⟨f,rfl,rfl,a⟩ := h
  refine ⟨f.symm,f.symm_apply_apply _,f.symm_apply_apply _,fun X Y => ?_⟩
  simpa using (a (f.symm X) (f.symm Y)).symm

theorem Along.trans (h : Along D E U V) (k : Along U V A B) : Along D E A B := by
  obtain ⟨f,rfl,rfl,a⟩ := h
  obtain ⟨g,rfl,rfl,b⟩ := k
  exact ⟨f.trans g,rfl,rfl,fun X Y => (a X Y).trans (b _ _)⟩

def movement (p : P) : Equiv.Perm (Space 32) where
  toFun X := acted X p
  invFun X := acted X p⁻¹
  left_inv X := by dsimp only; rw [← acted_mul,mul_inv_cancel,acted_id]
  right_inv X := by dsimp only; rw [← acted_mul,inv_mul_cancel,acted_id]

theorem movement_edge (p : P) (D E : Space 32) :
    Along D E (acted D p) (acted E p) := by
  refine ⟨movement p,rfl,rfl,fun X Y => ⟨fun g => g.map p,fun g => ?_⟩⟩
  change Across (acted X p) (acted Y p) at g
  have q := g.map p⁻¹
  rwa [← acted_mul,← acted_mul,mul_inv_cancel,acted_id,acted_id] at q

theorem mirror_pair (D E : Space 32) :
    Along D E (Polar.reflect D) (Polar.reflect E) := by
  refine ⟨Polar.reflection,rfl,rfl,fun X Y => ⟨Polar.flip_edge,fun g => ?_⟩⟩
  change Across (Polar.reflect X) (Polar.reflect Y) at g
  simpa only [Polar.twice] using Polar.flip_edge g

theorem reverse_base :
    Along D3 (acted D5 matchPerm) (acted D5 matchPerm) D3 := by
  have different : Polar.Mirror (acted D5 matchPerm) (acted D3 matchPerm⁻¹) :=
    ⟨D5,D3,_,_,.inr ⟨rfl,rfl⟩,Polar.aligned,act _ _,act _ _⟩
  have h := mirror_pair D3 (acted D5 matchPerm)
  rw [Polar.reflect_base,Polar.reflected different] at h
  have g := h.trans (movement_edge matchPerm _ _)
  rwa [← acted_mul,inv_mul_cancel,acted_id] at g

theorem aligned_pair (t : Across D E) (a : Equivalent D D3) :
    Along D3 (acted D5 matchPerm) D E := by
  obtain ⟨p,u,v⟩ := shared_parent t.1 a (bridge_35 a t)
  have h := movement_edge p D3 (acted D5 matchPerm)
  rwa [fixed u,← acted_mul,fixed v] at h

theorem any_pair (t : Across D E) : Along D3 (acted D5 matchPerm) D E := by
  rcases t.1.1.cases with a|a
  · exact aligned_pair t a
  · exact reverse_base.trans (aligned_pair t.flip (bridge_53 a t)).flip

theorem arcs (D E U V : Space 32) (t : Across D E) (u : Across U V) :
    ∃ f : Equiv.Perm (Space 32), f D = U ∧ f E = V ∧
      ∀ X Y, Across X Y ↔ Across (f X) (f Y) :=
  (any_pair t).symm.trans (any_pair u)

theorem homogeneous (D E : Space 32) (d : Optimal D) (e : Optimal E) :
    ∃ f : Equiv.Perm (Space 32), f D = E ∧
      ∀ X Y, Across X Y ↔ Across (f X) (f Y) := by
  obtain ⟨U,a,_⟩ := alternative D d
  obtain ⟨V,b,_⟩ := alternative E e
  obtain ⟨f,h,_,w⟩ := arcs _ _ _ _ a b
  exact ⟨f,h,w⟩

end
end ThreeWeight.General.Peer32
