module
public import Peer32Walk

/-! The full graph has a two-colouring obtained from permutation parity and parent type. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32 Hyper32

open Equiv.Perm (sign)

variable {D E : Space 32} {p q : P}

/-- Choose opposite parities for the two standard parents. -/
def Red (D : Space 32) : Prop :=
  (∃ p, Carries D3 D p ∧ sign p = 1) ∨ (∃ p, Carries D5 D p ∧ sign p = -1)

theorem red3 (h : Carries D3 D p) : Red D ↔ sign p = 1 := by
  refine ⟨fun t => ?_, fun r => .inl ⟨p,h,r⟩⟩
  rcases t with ⟨q,a,r⟩|⟨q,a,r⟩
  · exact (sign_equal (.inl rfl) h a).trans r
  · exact (inequivalent (same (h.trans a.symm))).elim

theorem red5 (h : Carries D5 D p) : Red D ↔ sign p = -1 := by
  refine ⟨fun t => ?_, fun r => .inr ⟨p,h,r⟩⟩
  rcases t with ⟨q,a,r⟩|⟨q,a,r⟩
  · exact (inequivalent (same (a.trans h.symm))).elim
  · exact (sign_equal (.inr rfl) h a).trans r

private theorem opposite (x : ℤˣ) : x = 1 ↔ ¬ x = -1 := by
  rcases Int.units_eq_one_or x with rfl|rfl <;> decide

theorem within_split (h : Within D E) : Red D ↔ ¬ Red E := by
  obtain ⟨i,j,ne,pair⟩ := adjacent_swap h.1 h.2
  rcases h.1.1.cases with a|a
  · obtain ⟨p,hp⟩ := a.symm
    have g : Carries D3 D p := hp
    rw [red3 g,red3 (g.trans pair),map_mul,Equiv.Perm.sign_swap ne]
    rcases Int.units_eq_one_or (sign p) with r|r <;> rw [r] <;> decide
  · obtain ⟨p,hp⟩ := a.symm
    have g : Carries D5 D p := hp
    rw [red5 g,red5 (g.trans pair),map_mul,Equiv.Perm.sign_swap ne]
    rcases Int.units_eq_one_or (sign p) with r|r <;> rw [r] <;> decide

theorem cross_split (h : Across D E) (d : Equivalent D D3)
    (e : Equivalent E D5) : Red D ↔ ¬ Red E := by
  obtain ⟨p,g,v⟩ := shared_parent h.1 d e
  rw [red3 g,red5 v,map_mul,match_even,one_mul]
  exact opposite _

theorem edge_split (h : Adj D E) : Red D ↔ ¬ Red E := by
  by_cases a : Equivalent D E
  · exact within_split ⟨h,a⟩
  rcases h.1.cases with d|d <;> rcases h.2.1.cases with e|e
  · exact (a (d.trans e.symm)).elim
  · exact cross_split ⟨h,a⟩ d e
  · rw [cross_split (Across.flip ⟨h,a⟩) e d,not_not]
  · exact (a (d.trans e.symm)).elim

theorem bipartite : ∃ f : Space 32 → Bool, ∀ D E, Adj D E → f D ≠ f E := by
  refine ⟨fun D => decide (Red D),fun D E h => ?_⟩
  by_cases r : Red E <;> simp [edge_split h,r]

end
end ThreeWeight.General.Peer32
