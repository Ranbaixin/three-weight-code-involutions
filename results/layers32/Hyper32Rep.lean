module
public import Hyper32Iso
public import Deep32
import Mathlib.Tactic.FinCases

/-! Reduction of all extendible distance-twelve ten-dimensional codes to nine representatives. -/
@[expose] public section
namespace ThreeWeight.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32

/-- A supercode uses the same 32 labelled positions. -/
def Liftable (C : Space 32) :=
  ∃ D : Space 32, far D ∧ Module.finrank B D = 11 ∧ C ≤ D

def Eligible (C : Space 32) :=
  far C ∧ Module.finrank B C = 10 ∧ Liftable C

theorem of_parent {C D : Space 32} (kc : Module.finrank B C = 10)
    (hd : far D) (kd : Module.finrank B D = 11) (le : C ≤ D) : Eligible C := by
  refine ⟨?_,kc,D,hd,kd,le⟩
  intro x hx
  exact hd ⟨x.val,le x.property⟩
    (fun e => hx (Subtype.ext (congrArg (fun y : D => y.val) e)))

theorem lift_complement (C : Space 32) (h : Allowed C)
    (k : Module.finrank B C = 10) : Eligible C := by
  have he := extension_spec C h k
  exact of_parent k (extended_far _ he.1) he.2 (le_extension C)

theorem of_cut (r : Rows) (hr : Good r) (t : Point) (k : Fin 10) :
    Eligible (cut r t k) ∧ ones ∈ cut r t k := by
  have h := cut_rank r hr t k
  exact ⟨of_parent h.2 (extended_far _ hr.2.1) hr.2.2 h.1,one_cut r t k⟩

theorem model_spec (i : Fin 5) : Eligible (model i) ∧ ones ∈ model i := by
  fin_cases i
  · exact of_cut rows3 good3 first 0
  · exact of_cut rows3 good3 together 0
  · exact of_cut rows5 good5 first 0
  · exact of_cut rows5 good5 together 0
  · exact of_cut rows3 good3 second 5

theorem avoiding (C : Space 32) (h : Eligible C) (ho : ones ∉ C) :
    Allowed C := by
  obtain ⟨y,hy⟩ := (radius_iff_extension C h.1 h.2.1).mpr h.2.2
  exact ((far_iff_flip C h.1 h.2.1 ho y).mp (le_of_eq hy.symm)).1

def family : Fin 4 ⊕ Fin 5 → Space 32 := Sum.elim rep model

theorem valid (i : Fin 4 ⊕ Fin 5) : Eligible (family i) := by
  rcases i with i|i
  · exact lift_complement (rep i) (rep_spec i).2.1 (rep_spec i).2.2.1
  · exact (model_spec i).1

end
end ThreeWeight.General.Hyper32
