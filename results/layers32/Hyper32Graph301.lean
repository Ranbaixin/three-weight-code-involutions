module
public import Hyper32GraphCount
public import Hyper32Defs

/-! A checked pair-sum graph and coordinate profiles for hyperplane 4. -/
@[expose] public section
namespace ThreeWeight.General.Hyper32.Graph.M301
open Sep32 Sharp32.Orbit32
open Group32 (I)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16384

private def generators : Basis := row (axis rows3 second 5) 0
private def cols : Matrix := ![32,33,290,483,356,997,742,167,872,809,106,235,300,1005,174,687,496,625,754,435,820,565,694,887,120,953,378,635,444,253,574,959]
private def mask : ℕ := 0x202000000000820000000000000000800100000000000010020000000000000400400000000000408000000000000802000000000000402000000000000000010008000000001008000000000000040000100000000000001004000000002000080000000000000040800000000001000400000000000000000300000000
private def adj : Edges := ![497234108,777203836,1202503907,2338111699,3510240203,3795125191,1959398462,3099921469,2736634928,1395555376,2890392512,1552667584,986827523,904054531,3396615692,3317185804,817634723,813444691,3236120492,3235089244,63689018,63431221,205419722,205371589,3157304093,2083541806,3821055047,3552599179,3405986513,3338876386,1041025652,1024247224]
private def slice2 : I → ℕ := ![3570,3550,3465,3145,3233,3494,3570,3550,3233,3265,3233,3265,3233,3265,3550,3570,3265,3233,3570,3550,3233,3494,3233,3494,3550,3570,3494,3233,3233,3265,3494,3233]

private theorem columns : Packed generators cols := by decide +kernel
private theorem image : ImageTest cols mask := by decide +kernel
private theorem table : GraphTest adj cols mask := by decide +kernel
private theorem represents : Models (rowSpace generators) adj := models columns image table

private def slice0 : I → ℕ := ![3465,3145,3570,3550,3570,3550,3233,3494,3233,3265,3233,3265,3550,3570,3233,3265,3570,3550,3265,3233,3233,3494,3233,3494,3494,3233,3550,3570,3494,3233,3233,3265]
private def slice5 : I → ℕ := ![3550,3570,3494,3233,3145,3465,3550,3570,3570,3550,3265,3233,3265,3233,3265,3233,3494,3233,3494,3233,3550,3570,3233,3265,3233,3494,3265,3233,3233,3494,3570,3550]

private theorem uneven : AsymmetryTest cols := by decide +kernel
/-- Check the three anchored profiles separately to bound peak kernel memory. -/
private theorem zeroWeights : ∀ i : I, weight adj 0 i = slice0 i := by decide +kernel
private theorem twoWeights : ∀ i : I, weight adj 2 i = slice2 i := by decide +kernel
private theorem fiveWeights : ∀ i : I, weight adj 5 i = slice5 i := by decide +kernel
private theorem profiles : TripleTest adj slice0 slice2 slice5 :=
  ⟨zeroWeights,twoWeights,fiveWeights,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem upper : Group32.order (model 4) ≤ 160 :=
  triple_bound represents (asymmetric columns uneven) profiles

end ThreeWeight.General.Hyper32.Graph.M301
