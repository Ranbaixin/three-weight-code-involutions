module

public import QuadPart0
public import QuadPart1
public import QuadPart2
public import QuadPart3
public import QuadPart4
public import QuadPart5
public import QuadPart6
public import QuadPart7
/-! Replay the exact four-point catalogue inside the kernel. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Anchor
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def catalogue : List (List ℕ) :=
  at_1 ++
  at_2 ++
  at_3 ++
  at_4 ++
  at_5 ++
  at_6 ++
  at_7 ++
  at_8 ++
  at_9 ++
  at_10 ++
  at_11 ++
  at_12 ++
  at_13 ++
  at_14 ++
  at_15 ++
  at_16 ++
  at_17 ++
  at_18 ++
  at_19 ++
  at_20 ++
  at_21 ++
  at_22 ++
  at_23 ++
  at_24 ++
  at_25 ++
  at_26 ++
  at_27 ++
  at_28 ++
  at_29 ++
  at_30 ++
  at_31 ++
  at_32 ++
  at_33 ++
  at_34 ++
  at_35 ++
  at_36 ++
  at_37 ++
  at_38 ++
  at_39 ++
  at_40 ++
  at_41 ++
  at_42 ++
  at_43 ++
  at_44 ++
  at_45 ++
  at_46 ++
  at_47 ++
  at_48 ++
  at_49 ++
  at_50 ++
  at_51 ++
  at_52 ++
  at_53 ++
  at_54 ++
  at_55 ++
  at_56 ++
  at_57 ++
  at_58 ++
  at_59 ++
  at_60 ++
  at_61 ++
  at_62 ++
  at_63

theorem catalogue_exact : anchors = catalogue := by
  rw [anchors,show List.range' 1 63 = [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63] by decide +kernel]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,at_1_exact,at_2_exact,at_3_exact,at_4_exact,at_5_exact,at_6_exact,at_7_exact,at_8_exact,at_9_exact,at_10_exact,at_11_exact,at_12_exact,at_13_exact,at_14_exact,at_15_exact,at_16_exact,at_17_exact,at_18_exact,at_19_exact,at_20_exact,at_21_exact,at_22_exact,at_23_exact,at_24_exact,at_25_exact,at_26_exact,at_27_exact,at_28_exact,at_29_exact,at_30_exact,at_31_exact,at_32_exact,at_33_exact,at_34_exact,at_35_exact,at_36_exact,at_37_exact,at_38_exact,at_39_exact,at_40_exact,at_41_exact,at_42_exact,at_43_exact,at_44_exact,at_45_exact,at_46_exact,at_47_exact,at_48_exact,at_49_exact,at_50_exact,at_51_exact,at_52_exact,at_53_exact,at_54_exact,at_55_exact,at_56_exact,at_57_exact,at_58_exact,at_59_exact,at_60_exact,at_61_exact,at_62_exact,at_63_exact]
  rfl

theorem catalogue_length : catalogue.length = 131 := by decide +kernel

theorem catalogue_covers {P : Prefix} (c : Candidate 1 P)
    (mn : ∀ (g : Sym) (a : Point), a ∈ P 0 → score P ≤ score (g.act a P)) :
    ∃ L ∈ catalogue, (P 0).image value = L.toFinset := by
  rw [← catalogue_exact]
  exact four_point_coverage c mn

end ThreeWeight.Unrestricted.Joint.Anchor
