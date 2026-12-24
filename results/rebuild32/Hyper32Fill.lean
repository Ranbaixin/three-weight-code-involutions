module
public import Hyper32Swap
public import Hyper32Values
public import Hyper32Graph
public import Hyper32Mass
public import Hyper32MassTransfer
public import Complete32
import Mathlib.Tactic.FinCases

/-! Sharp automorphism bounds account for every hyperplane through the constant. -/
@[expose] public section
namespace ThreeWeight.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32

open Group32 (order order_congr card3 card5)

theorem member_cut (r : Rows) (hr : Good r) (t : Point) (k : Fin 10) :
    Member (parent r) (cut r t k) :=
  ⟨(cut_rank r hr t k).1,(cut_rank r hr t k).2,one_cut r t k⟩

theorem separate (i j : Fin 5) (h : i ≠ j) : ¬ Equivalent (model i) (model j) :=
  fun he => h (model_distinct _ _ he)

def census (D X Y Z : Space 32) : Prop :=
  Nat.card {C : Space 32 // Member D C} = 1023 ∧
    order X = 10 ∧ order Y = 20 ∧ order Z = 160 ∧
    orbitSize D X = 496 ∧ orbitSize D Y = 496 ∧ orbitSize D Z = 31

theorem census3 : census D3 (model 0) (model 1) (model 4) :=
  three_mass rows3 good3 card3 _ _ _
    (member_cut rows3 good3 first 0) (member_cut rows3 good3 together 0)
    (member_cut rows3 good3 second 5)
    (separate 0 1 (by decide)) (separate 0 4 (by decide)) (separate 1 4 (by decide))
    (Graph.top_bound 0) (Graph.top_bound 1) (Graph.top_bound 4)
    (pair_bad rows3 good3 (by decide +kernel) (by decide +kernel))

theorem census5 : census D5 (model 2) (model 3) (model 4) := by
  have hx := three_mass rows5 good5 card5 _ _ _
    (member_cut rows5 good5 first 0) (member_cut rows5 good5 together 0)
    (member_cut rows5 good5 second 5)
    (separate 2 3 (by decide)) (fun h => separate 2 4 (by decide) (h.trans shared))
    (fun h => separate 3 4 (by decide) (h.trans shared))
    (Graph.top_bound 2) (Graph.top_bound 3)
    (le_trans (le_of_eq (order_congr shared)) (Graph.top_bound 4))
    (pair_bad rows5 good5 (by decide +kernel) (by decide +kernel))
  rw [order_congr shared,orbit_congr (Equivalent.refl _) shared] at hx
  exact hx

theorem cover3 (C : Space 32) (h : Member D3 C) :
    Equivalent C (model 0) ∨ Equivalent C (model 1) ∨ Equivalent C (model 4) :=
  three_cover _ _ _ _ (separate 0 1 (by decide)) (separate 0 4 (by decide))
    (separate 1 4 (by decide)) census3.1 census3.2.2.2.2 C h

theorem cover5 (C : Space 32) (h : Member D5 C) :
    Equivalent C (model 2) ∨ Equivalent C (model 3) ∨ Equivalent C (model 4) :=
  three_cover _ _ _ _ (separate 2 3 (by decide)) (separate 2 4 (by decide))
    (separate 3 4 (by decide)) census5.1 census5.2.2.2.2 C h

theorem move_into {C D E : Space 32} (le : C ≤ D) (kc : Module.finrank B C = 10)
    (ho : ones ∈ C) (h : Equivalent D E) :
    ∃ F, Member E F ∧ Equivalent C F := by
  obtain ⟨p,hp⟩ := h
  let F := C.map (pull p).toLinearMap
  have eq : Equivalent C F := ⟨p,mem_map_pull p C⟩
  refine ⟨F,⟨?_,eq.finrank.symm.trans kc,(mem_map_pull p C ones).mp ho⟩,eq⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (hp x).mp (le hx)

theorem containing (C : Space 32) (h : Eligible C) (ho : ones ∈ C) :
    ∃ i : Fin 5, Equivalent C (model i) := by
  obtain ⟨_,kc,D,hd,kd,le⟩ := h
  rcases parent_exhaustion D (Parent32.forced D hd kd) kd with h3|h5
  · obtain ⟨F,hf,e⟩ := move_into le kc ho h3
    rcases cover3 F hf with g|g|g
    · exact ⟨0,e.trans g⟩
    · exact ⟨1,e.trans g⟩
    · exact ⟨4,e.trans g⟩
  · obtain ⟨F,hf,e⟩ := move_into le kc ho h5
    rcases cover5 F hf with g|g|g
    · exact ⟨2,e.trans g⟩
    · exact ⟨3,e.trans g⟩
    · exact ⟨4,e.trans g⟩

theorem covers (C : Space 32) (h : Eligible C) :
    ∃ i : Fin 4 ⊕ Fin 5, Equivalent C (family i) := by
  by_cases ho : ones ∈ C
  · obtain ⟨i,e⟩ := containing C h ho
    exact ⟨.inr i,e⟩
  · obtain ⟨i,e⟩ := rep_covers C (avoiding C h ho) h.2.1
    exact ⟨.inl i,e⟩


end
end ThreeWeight.General.Hyper32
