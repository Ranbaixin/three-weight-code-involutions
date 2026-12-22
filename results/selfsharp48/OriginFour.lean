module
public import Branch
public import QuadTrial
public import Cell0
public import Cell1
public import Cell2
public import Cell3
public import Cell4

@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Check
open Grid Anchor
set_option maxHeartbeats 3000000

theorem close_quads : ∀ v ∈ quadCharts, chartScope 1 v.1 v.2 := by
  intro v h
  simp only [quadCharts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact cell0.closed
  · exact cell1.closed
  · exact cell2.closed
  · exact cell3.closed
  · exact cell4.closed

theorem four_impossible : Impossible 1 := by
  apply minimize _ score
  intro P D c m mn
  obtain ⟨v,h,im,rep⟩ := project_quad c mn
  exact close_quads v h _ _ c m im rep

end ThreeWeight.Unrestricted.Joint.Check
