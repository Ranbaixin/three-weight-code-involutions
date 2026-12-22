module
public import Dispatch

/-! A generator witnessing the pinned rows can be chosen at minimum origin
rank. The rank depends on the size of the origin layer. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Check
open Finset Anchor Grid
open scoped Classical

def Impossible (s : ℤ) :=
  ∀ (P : Prefix) (D : Generator), Candidate s P → (∀ z, pinned s P z (rows D 0 z)) → False

theorem minimize (s : ℤ) (f : Prefix → ℕ)
    (h : ∀ (P : Prefix) (D : Generator), Candidate s P → (∀ z, pinned s P z (rows D 0 z)) →
      (∀ (g : Sym) (a : Point), a ∈ P 0 → f P ≤ f (g.act a P)) → False) :
    Impossible s := by
  intro P D c m
  let goal (n : ℕ) := ∃ (Q : Prefix) (U : Generator), f Q = n ∧ Candidate s Q ∧
    ∀ z, pinned s Q z (rows U 0 z)
  have ex : ∃ n, goal n := ⟨_,P,D,rfl,c,m⟩
  obtain ⟨Q,U,e,d,w⟩ := Nat.find_spec ex
  apply h Q U d w
  intro g a ha
  rw [e]
  exact Nat.find_min' ex ⟨_,_,rfl,g.preserve a d w ha,g.transport a w⟩

theorem from_branches (two : Impossible (-1)) (four : Impossible 1) : NoColumns := by
  rintro ⟨A,h⟩
  obtain ⟨s,P,D,hs,c,m⟩ := get_prefix h
  rcases hs with rfl|rfl
  · exact four P D c m
  · exact two P D c m

theorem chart_two
    (six : ∀ l ∈ sixCharts, chartScope (-1) [0,6] l)
    (long : ∀ l ∈ longCharts, chartScope (-1) [0,23] l) :
    Impossible (-1) := by
  apply minimize _ Anchor.rank
  intro P D c m mn
  rcases two_shapes c mn with h|h
  · obtain ⟨l,mem,r⟩ := project_six c h
    exact six l mem _ _ c m (by simp [h,value_zero,value_pt]) r
  obtain ⟨l,mem,r⟩ := project_long c h
  exact long l mem _ _ c m (by simp [h,value_zero,value_pt]) r

end ThreeWeight.Unrestricted.Joint.Check
