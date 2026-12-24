module
public import Hyper32Graph310
public import Hyper32Graph311
public import Hyper32Graph510
public import Hyper32Graph511
public import Hyper32Graph301

/-! Bounds on the five permutation groups. All 32 positions are counted. -/
@[expose] public section
namespace ThreeWeight.General.Hyper32.Graph

theorem top_bound (i : Fin 5) :
    Group32.order (Hyper32.model i) ≤ Hyper32.limits i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact M310.upper
  · exact M311.upper
  · exact M510.upper
  · exact M511.upper
  · exact M301.upper

end ThreeWeight.General.Hyper32.Graph
