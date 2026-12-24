module
public import Peer32Stars

/-! Pairs with only one common neighbour at a root form a circulant. -/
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

/-- The connection set consists of the signed powers of two modulo 31. -/
def signed (d : X) := ∃ b : Y, d = doublePower b ∨ d = -doublePower b
instance signed_dec (d : X) : Decidable (signed d) := by unfold signed; infer_instance

theorem thin_left_zero (j : X) : Thin D3 (left 0) (left j) ↔ signed j := by
  have c : ∀ a : X, signed a ↔ a ≠ 0 ∧ ∀ i : X, i ≠ 0 → partner i ≠ a :=
    by decide +kernel
  rw [c]
  constructor
  · rintro ⟨e,g⟩
    refine ⟨fun k => e (congrArg left k.symm),fun i hi h => ?_⟩
    have hj : j ≠ 0 := fun k => e (congrArg left k.symm)
    have k := g _ (right_edge i) ((bridge hi hj).mpr h)
    exact hi (right_inj (k.trans right_zero.symm))
  · rintro ⟨e,g⟩
    refine ⟨fun k => e (left_inj k.symm),fun Z v w => ?_⟩
    obtain ⟨i,rfl⟩ := right_all v
    by_cases t : i = 0
    · rw [t,right_zero]
    exact (g i t ((bridge t e).mp w)).elim

theorem thin_right_zero (i : X) : Thin (left 0) (right 0) (right i) ↔ signed i := by
  have c : ∀ a : X, signed a ↔ a ≠ 0 ∧ partner a = 0 := by decide +kernel
  rw [c]
  constructor
  · rintro ⟨e,g⟩
    refine ⟨fun k => e (congrArg right k.symm),?_⟩
    by_contra a
    have h : Across (right 0) (left (partner i)) := by rw [right_zero]; exact left_edge _
    exact a (left_inj (g _ h (build_pair i a).flip))
  · rintro ⟨e,g⟩
    refine ⟨fun k => e (right_inj k.symm),fun Z v w => ?_⟩
    rw [right_zero] at v
    obtain ⟨j,rfl⟩ := left_all v
    by_cases t : j = 0
    · rw [t]
    exact (t (((bridge e t).mp w.flip).symm.trans g)).elim

theorem thin_left (i j : X) : Thin D3 (left i) (left j) ↔ signed (j-i) := by
  have g := move_thin (iso_move (h i 0)) D3 (left 0) (left (j-i))
  change _ ↔ Thin (acted _ _) (acted _ _) (acted _ _) at g
  rw [keep_left,left_shift,left_shift,zero_add,sub_add_cancel,thin_left_zero] at g
  exact g.symm

theorem thin_right (i j : X) :
    Thin (left 0) (right i) (right j) ↔ signed (j-i) := by
  have g := move_thin (iso_move (B i)) (left 0) (right 0) (right (j-i))
  change _ ↔ Thin (acted _ _) (acted _ _) (acted _ _) at g
  rw [keep_right,right_shift,right_shift,zero_add,sub_add_cancel,thin_right_zero] at g
  exact g.symm


end Squares

end
end ThreeWeight.General.Peer32
