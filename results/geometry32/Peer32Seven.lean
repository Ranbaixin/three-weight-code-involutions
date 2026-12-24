module
public import Peer32Metric
public import Peer32Twin
public import Peer32Colour
public import Peer32CoreEdge

/-! Diameter seven and the intrinsic pairing by automorphism group. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32 Hyper32

open Relation Group32

theorem coverage : Five := by
  intro E h e
  obtain ⟨U,V,X,Y,a,b,c,d,f⟩ := five_steps E h e
  exact Walk.five a b c d f

theorem no_second_fixed : Moved := small_stab

theorem diameter_bound (D E : Space 32) (h : Optimal D) (g : ReflTransGen Across D E) :
    ∃ n ≤ 7, Walk n D E := max_dist coverage D E h g

theorem opposite_vertex (D : Space 32) (d : Optimal D) :
    ∃! E : Space 32, Farthest D E := unique_far coverage D d

theorem opposite_iff (D E : Space 32) (d : Optimal D) (e : Optimal E) :
    Farthest D E ↔ E ≠ D ∧ isometries D = isometries E :=
  antipode coverage no_second_fixed D E d e

theorem pair_by_group (D : Space 32) (d : Optimal D) :
    ∃! E, Optimal E ∧ E ≠ D ∧ isometries D = isometries E :=
  group_pair coverage no_second_fixed D d

theorem opposite_across (D E : Space 32) (d : Optimal D) (g : Farthest D E) :
    Optimal E ∧ ¬ Equivalent D E :=
  ⟨(antipode_group coverage d g).1,opposite_type coverage d g⟩

theorem core_within (D E : Space 32) (h : Within D E) :
    Nat.card (Core D ∩ Core E : Set W) = 32 := by
  obtain ⟨i,j,s,g⟩ := adjacent_swap h.1 h.2
  exact core_swap_size h.1.1 s g

end
end ThreeWeight.General.Peer32
