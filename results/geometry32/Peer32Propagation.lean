module
public import Peer32StarAction

/-! Propagation of a fixed star to a whole connected component. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32 Hyper32

namespace Squares
open Metric Group32
open scoped Fin.CommRing

variable {D E : Space 32} {f g : Equiv.Perm (Space 32)}

theorem iso_inv (u : Iso f) : Iso f.symm := by
  intro U V
  simpa using (u (f.symm U) (f.symm V)).symm

theorem iso_seq (v : Iso f) (w : Iso g) : Iso (f.trans g) :=
  fun U V => (v U V).trans (w _ _)

def StarFixed (f : Equiv.Perm (Space 32)) (D : Space 32) :=
  f D = D ∧ ∀ U, Across D U → f U = U

theorem propagate_base (a : Iso f) (b : StarFixed f D3) : StarFixed f (left 0) := by
  have v := b.2 _ (left_edge 0)
  obtain ⟨c,x,y⟩ := at_edge a b.1 v
  have u := left_inj ((x 1).symm.trans (b.2 _ (left_edge 1)))
  rw [mul_one] at u
  refine ⟨v,fun E e => ?_⟩
  obtain ⟨i,rfl⟩ := right_all e
  rw [y,u,one_mul]

theorem propagate (a : Iso f) (b : StarFixed f D) (e : Across D E) :
    StarFixed f E := by
  have r := any_pair e
  rw [← left_zero] at r
  obtain ⟨k,d,u,h⟩ := r
  have t : Iso k := h
  let p := (k.trans f).trans k.symm
  have q : Iso p := iso_seq (iso_seq t a) (iso_inv t)
  have fixed (X : Space 32) : p X = X ↔ f (k X) = k X :=
    k.symm_apply_eq
  have v : StarFixed p D3 := by
    refine ⟨(fixed _).mpr (by rw [d,b.1]),fun U m => (fixed _).mpr ?_⟩
    have w := (t _ _).mp m
    rw [d] at w
    exact b.2 _ w
  have y := propagate_base q v
  refine ⟨b.2 E e,fun W w => ?_⟩
  obtain ⟨X,rfl⟩ := k.surjective W
  exact (fixed X).mp (y.2 _ ((t _ _).mpr (by rwa [u])))

theorem propagate_all (a : Iso f) (b : StarFixed f D)
    (r : Relation.ReflTransGen Across D E) : StarFixed f E := by
  induction r with
  | refl => exact b
  | tail _ e ih => exact propagate a ih e

theorem determined (a : Iso f) (b : Iso g) (e : f D3 = g D3)
    (h : ∀ i, f (left i) = g (left i)) (C : Space 32) (k : basePart C) : f C = g C := by
  have q := iso_seq a (iso_inv b)
  have s : StarFixed (f.trans g.symm) D3 := by
    refine ⟨g.symm_apply_eq.mpr e,fun W w => ?_⟩
    obtain ⟨i,rfl⟩ := left_all w
    exact g.symm_apply_eq.mpr (h i)
  exact g.symm_apply_eq.mp (propagate_all q s (component_base.mpr k)).1


end Squares

end
end ThreeWeight.General.Peer32
