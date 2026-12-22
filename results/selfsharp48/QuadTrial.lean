module
public import QuadProject
public import QuadCatalogue

/-! The projection filter runs on the kernel-checked list of 131 layers. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Grid
open Finset Anchor
open scoped Classical
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def series0 := at_1 ++ at_2 ++ at_3 ++ at_4 ++ at_5 ++ at_6 ++ at_7 ++ at_8
theorem quad_trial0 : series0.all listTrial = true := by decide +kernel
def series1 := at_9 ++ at_10 ++ at_11 ++ at_12 ++ at_13 ++ at_14 ++ at_15 ++ at_16
theorem quad_trial1 : series1.all listTrial = true := by decide +kernel
def series2 := at_17 ++ at_18 ++ at_19 ++ at_20 ++ at_21 ++ at_22 ++ at_23 ++ at_24
theorem quad_trial2 : series2.all listTrial = true := by decide +kernel
def series3 := at_25 ++ at_26 ++ at_27 ++ at_28 ++ at_29 ++ at_30 ++ at_31 ++ at_32
theorem quad_trial3 : series3.all listTrial = true := by decide +kernel
def series4 := at_33 ++ at_34 ++ at_35 ++ at_36 ++ at_37 ++ at_38 ++ at_39 ++ at_40
theorem quad_trial4 : series4.all listTrial = true := by decide +kernel
def series5 := at_41 ++ at_42 ++ at_43 ++ at_44 ++ at_45 ++ at_46 ++ at_47 ++ at_48
theorem quad_trial5 : series5.all listTrial = true := by decide +kernel
def series6 := at_49 ++ at_50 ++ at_51 ++ at_52 ++ at_53 ++ at_54 ++ at_55 ++ at_56
theorem quad_trial6 : series6.all listTrial = true := by decide +kernel
def series7 := at_57 ++ at_58 ++ at_59 ++ at_60 ++ at_61 ++ at_62 ++ at_63
theorem quad_trial7 : series7.all listTrial = true := by decide +kernel
theorem trials : catalogue.all listTrial = true := by
  have e : catalogue = series0 ++ series1 ++ series2 ++ series3 ++ series4 ++ series5 ++ series6 ++ series7 := by
    simp only [catalogue,series0,series1,series2,series3,series4,series5,series6,series7,List.append_assoc]
  rw [e]
  simp only [List.all_append,quad_trial0,quad_trial1,quad_trial2,quad_trial3,quad_trial4,quad_trial5,quad_trial6,quad_trial7,Bool.and_self]

theorem project_quad {P : Prefix} (c : Candidate 1 P)
    (mn : ∀ (g : Sym) (a : Point), a ∈ P 0 → score P ≤ score (g.act a P)) :
    ∃ v ∈ quadCharts, (P 0).image value = v.1.toFinset ∧ Represents P v.2 := by
  obtain ⟨L,mem,im⟩ := catalogue_covers c mn
  obtain ⟨w,k,e⟩ := listTrial_sound c im (List.all_eq_true.mp trials _ mem)
  exact ⟨_,k,im,e⟩

end ThreeWeight.Unrestricted.Joint.Grid
