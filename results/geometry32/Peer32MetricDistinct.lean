module
public import Peer32MetricTag
public import Peer32MetricPath

/-! Counting disjoint groups of labelled endpoints using only path witnesses and two-sided scaling. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open scoped Classical

structure Witness where
  c : Y → C
  f : Bool
  w : PathWord
  regular : Good c f
  equation : poly c = ⇑(travel w)

namespace Witness

def key (r : Witness) := tag r.c

def pos (r : Witness) (a : X) (i : Y) : P := travel r.w * h a i
def reach (r : Witness) (a : X) (i : Y) : Space 32 := acted D5 (r.pos a i)

theorem aff (r : Witness) (a : X) (i : Y) : r.pos a i ∈ affine :=
  affine.mul_mem (travel_aff _) (h_aff _ _)

theorem visit (r : Witness) (a : X) (i : Y) : Five (r.reach a i) := by
  rw [reach,pos,acted_mul]
  exact five_move _ (travel_five _) _ _

theorem at_zero (r : Witness) (a : X) (i : Y) : r.pos a i 0 = 0 := by
  rw [pos,Equiv.Perm.mul_apply,h_zero,travel_zero]

theorem nontrivial (r : Witness) (a : X) (i : Y) : r.reach a i ≠ D5 := by
  intro e
  have p := act D5 (r.pos a i)
  change acted D5 (r.pos a i) = D5 at e
  rw [e] at p
  have v : travel r.w ∈ isometries D5 := by
    have v := (isometries D5).mul_mem (show r.pos a i ∈ isometries D5 from p)
      ((isometries D5).inv_mem (h5 a i))
    rwa [pos,mul_inv_cancel_right] at v
  rw [← common_group card3 card5] at v
  obtain ⟨u,b,k⟩ := h_exhaust _ v (travel_zero _)
  exact not_h _ r.regular.zero r.regular.one u b (r.equation.trans (congrArg (fun t : P => ⇑t) k))

variable {r s : Witness} {a b : X} {i j : Y}

theorem collision (e : r.reach a i = s.reach b j) :
    ∃ x y, poly r.c = sandwich x y (poly s.c)
      (b + doublePower j * (-(doublePower (-i) * a))) (j + -i) := by
  have p := act D5 (r.pos a i)
  change acted D5 (r.pos a i) = acted D5 (s.pos b j) at e
  rw [e] at p
  have v : r.pos a i * (s.pos b j)⁻¹ ∈ isometries D5 :=
    p.trans (act _ _).symm
  rw [← common_group card3 card5] at v
  have z : (r.pos a i * (s.pos b j)⁻¹) 0 = 0 := by
    have eq : (s.pos b j)⁻¹ 0 = 0 := by
      apply (s.pos b j).injective
      change (s.pos b j) ((s.pos b j).symm 0) = _
      rw [Equiv.apply_symm_apply,at_zero]
    rw [Equiv.Perm.mul_apply,eq,at_zero]
  obtain ⟨x,y,k⟩ := h_exhaust _ v z
  have q := congrArg (fun p : P => p * s.pos b j * (h a i)⁻¹) k
  rw [inv_mul_cancel_right,pos,mul_inv_cancel_right,pos,← mul_assoc,mul_assoc _ (h b j),
    h_inv,h_mul] at q
  refine ⟨x,y,?_⟩
  rw [r.equation,s.equation,q]
  rfl

theorem mono (e : r.reach a i = s.reach b j) : s.key ≤ r.key := by
  obtain ⟨_,_,k⟩ := collision e
  exact (tag_lower s.regular r.regular k).1

theorem separate (e : r.reach a i = r.reach b j) (ok : r.f=true ∨ j=i) :
    a=b ∧ i=j := by
  obtain ⟨x,y,k⟩ := collision e
  have rule := (tag_lower r.regular r.regular k).2 rfl
  obtain ⟨eq,m⟩ := rule (ok.imp_right (fun h => by rw [h,add_neg_cancel]))
  have ij : j=i := sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  rw [eq,m] at k
  have v := scale_unique r.regular r.regular k
  rw [ij,mul_neg,← mul_assoc,← power_add,add_neg_cancel,show doublePower 0 = 1 from rfl,one_mul] at v
  exact ⟨(sub_eq_zero.mp (show b-a=0 by rwa [sub_eq_add_neg])).symm,ij.symm⟩

end Witness

end
end ThreeWeight.General.Peer32.Metric
