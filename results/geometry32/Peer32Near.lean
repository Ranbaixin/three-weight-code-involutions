module
public import Peer32NearAssemble

/-! Counts of reachable endpoints at exact walk lengths. Repeated vertices are allowed. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Sep32 Layer

theorem walk_counts_D3 :
    Nat.card {E : Space 32 // Walk 1 D3 E} = 31 ∧
    Nat.card {E : Space 32 // Walk 2 D3 E} = 621 ∧
    Nat.card {E : Space 32 // Walk 3 D3 E} = 8246 ∧
    Nat.card {E : Space 32 // Walk 4 D3 E} = 46842 :=
  ⟨exact1.total area1_0_1,exact2.total area2_0_5,
   exact3.total area3_0_54,exact4.total area4_0_304⟩

end ThreeWeight.General.Peer32
