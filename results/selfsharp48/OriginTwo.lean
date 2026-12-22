module
public import Branch
public import Cell5
public import Cell6
public import Cell7
public import Cell8

@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Check
open Grid Anchor

theorem two_impossible : Impossible (-1) := by
  apply chart_two
  · intro v h
    simp only [sixCharts,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact cell5.closed
    · exact cell6.closed
  intro v h
  simp only [longCharts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact cell7.closed
  · exact cell8.closed

end ThreeWeight.Unrestricted.Joint.Check
