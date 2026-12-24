module
public import Peer32All
public import Peer32Reverse
public import Peer32Profile
public import Peer32Near
public import Peer32SecondSplit

/-! Intrinsic geometry of optimal binary [32,11,12] codes.
All positions are labelled. Equivalence means coordinate permutation.
No graph, list of representatives, or external classification is supplied.
A graph action on one component is extended by identity outside it. -/
@[expose] public section
namespace ThreeWeight.Geometry
open Finset Relation
open scoped Classical
noncomputable section

abbrev W := Fin 32 → ZMod 2
abbrev Code := Submodule (ZMod 2) W
abbrev Perm := Equiv.Perm (Fin 32)

def wt (w : W) := (univ.filter fun i => w i ≠ 0).card

def Optimal (D : Code) : Prop :=
  (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) ∧ Module.finrank (ZMod 2) D = 11

def Carries (D E : Code) (p : Perm) : Prop :=
  ∀ w : W, w ∈ D ↔ (fun i => w (p i)) ∈ E

def Equivalent (D E : Code) : Prop := ∃ p, Carries D E p

def Adj (D E : Code) : Prop :=
  Optimal D ∧ Optimal E ∧ E ≠ D ∧ Module.finrank (ZMod 2) (D ⊓ E : Code) = 10

def Within (D E : Code) : Prop := Adj D E ∧ Equivalent D E
def Across (D E : Code) : Prop := Adj D E ∧ ¬ Equivalent D E
def Part (D E : Code) := ReflTransGen Across D E

def ones : W := fun _ => 1
def groupOf (D : Code) := {p : Perm | Carries D D p}

def Core (D : Code) : Set W :=
  {w | w ∈ D ∧ ∀ p ∈ groupOf D, p*p = 1 →
    (fun i => w (p i)) = w ∨ (fun i => w (p i)) = w + ones}

def flat : Set W := {w | ∀ x y : Fin 32, w (x ^^^ y) = w x + w y + w 0}

def Walk (n : ℕ) (D E : Code) : Prop :=
  ∃ f : ℕ → Code, f 0 = D ∧ f n = E ∧ ∀ i < n, Across (f i) (f (i+1))

def Shell (n : ℕ) (D E : Code) : Prop :=
  Walk n D E ∧ ∀ k, Walk k D E → n ≤ k

def level (n : ℕ) (D : Code) := Nat.card {E : Code // Shell n D E}

def overlap (D E : Code) := Nat.card {K : Code // Across D K ∧ Across E K}

def Symmetry (f : Equiv.Perm Code) := ∀ D E, Across D E ↔ Across (f D) (f E)
def Supported (D : Code) (f : Equiv.Perm Code) :=
  Symmetry f ∧ ∀ C, ¬ Part D C → f C = C

theorem inhabited_graph :
    ∃ D E : Code, Across D E :=
  ⟨_,_,ThreeWeight.General.Peer32.across_start⟩

theorem swap_criterion (D E : Code) (d : Optimal D) :
    Within D E ↔
      ∃ i j : Fin 32, i ≠ j ∧ Carries D E (Equiv.swap i j) :=
  @ThreeWeight.General.Peer32.swap_criterion D E d

theorem within_components (D E : Code) (d : Optimal D) :
    ReflTransGen Within D E ↔ Equivalent D E :=
  @ThreeWeight.General.Peer32.within_iff D E d

theorem connected (D E : Code) (d : Optimal D) (e : Optimal E) :
    ReflTransGen Adj D E :=
  @ThreeWeight.General.Peer32.connected D E d e

theorem bipartite :
    ∃ f : Code → Bool, ∀ D E, Adj D E → f D ≠ f E :=
  @ThreeWeight.General.Peer32.bipartite

theorem core_chart (D : Code) (d : Optimal D) :
    ∃ p : Perm, ∀ w : W, w ∈ Core D ↔ (fun i => w (p i)) ∈ flat :=
  @ThreeWeight.General.Peer32.core_chart D d

theorem core_size (D : Code) (d : Optimal D) :
    Nat.card (Core D) = 64 :=
  @ThreeWeight.General.Peer32.core_size D d

theorem core_weight (D : Code) (d : Optimal D) (w : W) (h : w ∈ Core D)
    (z : w ≠ 0) (o : w ≠ ones) :
    wt w = 16 :=
  @ThreeWeight.General.Peer32.core_weight D d w h z o

theorem component_core (D E : Code) (d : Optimal D) (e : Optimal E) :
    Part D E ↔ Core D = Core E :=
  @ThreeWeight.General.Peer32.component_core D E d e

theorem core_within (D E : Code) (h : Within D E) :
    Nat.card (Core D ∩ Core E : Set W) = 32 :=
  @ThreeWeight.General.Peer32.core_within D E h

theorem part_count (D : Code) (d : Optimal D) :
    Nat.card {E : Code // Part D E} = 129024 :=
  @ThreeWeight.General.Peer32.part_count D d

theorem arcs (D E U V : Code) (a : Across D E) (b : Across U V) :
    ∃ f : Equiv.Perm Code, f D = U ∧ f E = V ∧ Symmetry f :=
  @ThreeWeight.General.Peer32.arcs D E U V a b

theorem diameter_bound (D E : Code) (d : Optimal D) (g : Part D E) :
    ∃ n ≤ 7, Walk n D E :=
  @ThreeWeight.General.Peer32.diameter_bound D E d g

theorem opposite_vertex (D : Code) (d : Optimal D) :
    ∃! E, Shell 7 D E :=
  @ThreeWeight.General.Peer32.opposite_vertex D d

theorem opposite_iff (D E : Code) (d : Optimal D) (e : Optimal E) :
    Shell 7 D E ↔ E ≠ D ∧ groupOf D = groupOf E :=
  by
    have m : groupOf D = groupOf E ↔ ThreeWeight.General.Sep32.isometries D =
        ThreeWeight.General.Sep32.isometries E := by
      refine ⟨fun g => SetLike.coe_injective g,fun g => ?_⟩
      exact congrArg (fun t : Subgroup Perm => (t : Set Perm)) g
    rw [m]
    exact ThreeWeight.General.Peer32.opposite_iff D E d e

theorem opposite_across (D E : Code) (d : Optimal D) (h : Shell 7 D E) :
    Optimal E ∧ ¬ Equivalent D E :=
  @ThreeWeight.General.Peer32.opposite_across D E d h

theorem meet_far (D E : Code) (d : Optimal D) (h : Shell 7 D E) :
    ((D ⊓ E : Code) : Set W) = Core D :=
  @ThreeWeight.General.Peer32.meet_far D E d h

theorem reverse_edge (D E U V : Code) (a : Across D E)
    (u : Shell 7 D U) (v : Shell 7 E V) :
    Module.finrank (ZMod 2) (U ⊓ V : Code) = 7 ∧ Shell 5 U V :=
  @ThreeWeight.General.Peer32.reverse_edge D E U V a u v

theorem symmetry_count (D : Code) (d : Optimal D) :
    Nat.card {f : Equiv.Perm Code // Supported D f} = 19998720 :=
  ThreeWeight.General.Peer32.Squares.symmetry_count D d

theorem coordinate_iff (D : Code) (d : Optimal D) (f : Equiv.Perm Code) (s : Symmetry f) :
    Equivalent D (f D) ↔ ∃ p : Perm, ∀ C, Part D C → Carries C (f C) p :=
  by
    have a := ThreeWeight.General.Peer32.Squares.coordinate_iff D d s
    constructor
    · intro h
      obtain ⟨p,e⟩ := a.mp h
      refine ⟨p,fun C c => ?_⟩
      rw [e C c]
      exact ThreeWeight.General.Peer32.act C p
    · rintro ⟨p,e⟩
      exact ⟨p,e D .refl⟩

theorem distance_profile (D : Code) (d : Optimal D) :
    level 0 D = 1 ∧ level 1 D = 31 ∧ level 2 D = 620 ∧ level 3 D = 8215 ∧
      level 4 D = 46221 ∧ level 5 D = 56265 ∧ level 6 D = 17670 ∧ level 7 D = 1 :=
  by
    obtain ⟨a,b,c,e⟩ := ThreeWeight.General.Peer32.walk_counts_D3
    exact ThreeWeight.General.Peer32.profile_of_visits a b c e d

theorem second_split (D : Code) (d : Optimal D) :
    Nat.card {E : Code // Shell 2 D E ∧ overlap D E = 1} = 310 ∧
    Nat.card {E : Code // Shell 2 D E ∧ overlap D E = 2} = 310 ∧
    ∀ E, Shell 2 D E → overlap D E = 1 ∨ overlap D E = 2 :=
  @ThreeWeight.General.Peer32.second_split D d

theorem unequal_intersections (D : Code) (d : Optimal D) :
    ¬ ∃ m : ℕ, ∀ E, Shell 2 D E → overlap D E = m :=
  @ThreeWeight.General.Peer32.unequal_intersections D d

end
end ThreeWeight.Geometry
