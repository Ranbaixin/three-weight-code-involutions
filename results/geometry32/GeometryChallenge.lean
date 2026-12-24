module
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.GetD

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
  by sorry

theorem swap_criterion (D E : Code) (d : Optimal D) :
    Within D E ↔
      ∃ i j : Fin 32, i ≠ j ∧ Carries D E (Equiv.swap i j) :=
  by sorry

theorem within_components (D E : Code) (d : Optimal D) :
    ReflTransGen Within D E ↔ Equivalent D E :=
  by sorry

theorem connected (D E : Code) (d : Optimal D) (e : Optimal E) :
    ReflTransGen Adj D E :=
  by sorry

theorem bipartite :
    ∃ f : Code → Bool, ∀ D E, Adj D E → f D ≠ f E :=
  by sorry

theorem core_chart (D : Code) (d : Optimal D) :
    ∃ p : Perm, ∀ w : W, w ∈ Core D ↔ (fun i => w (p i)) ∈ flat :=
  by sorry

theorem core_size (D : Code) (d : Optimal D) :
    Nat.card (Core D) = 64 :=
  by sorry

theorem core_weight (D : Code) (d : Optimal D) (w : W) (h : w ∈ Core D)
    (z : w ≠ 0) (o : w ≠ ones) :
    wt w = 16 :=
  by sorry

theorem component_core (D E : Code) (d : Optimal D) (e : Optimal E) :
    Part D E ↔ Core D = Core E :=
  by sorry

theorem core_within (D E : Code) (h : Within D E) :
    Nat.card (Core D ∩ Core E : Set W) = 32 :=
  by sorry

theorem part_count (D : Code) (d : Optimal D) :
    Nat.card {E : Code // Part D E} = 129024 :=
  by sorry

theorem arcs (D E U V : Code) (a : Across D E) (b : Across U V) :
    ∃ f : Equiv.Perm Code, f D = U ∧ f E = V ∧ Symmetry f :=
  by sorry

theorem diameter_bound (D E : Code) (d : Optimal D) (g : Part D E) :
    ∃ n ≤ 7, Walk n D E :=
  by sorry

theorem opposite_vertex (D : Code) (d : Optimal D) :
    ∃! E, Shell 7 D E :=
  by sorry

theorem opposite_iff (D E : Code) (d : Optimal D) (e : Optimal E) :
    Shell 7 D E ↔ E ≠ D ∧ groupOf D = groupOf E :=
  by sorry

theorem opposite_across (D E : Code) (d : Optimal D) (h : Shell 7 D E) :
    Optimal E ∧ ¬ Equivalent D E :=
  by sorry

theorem meet_far (D E : Code) (d : Optimal D) (h : Shell 7 D E) :
    ((D ⊓ E : Code) : Set W) = Core D :=
  by sorry

theorem reverse_edge (D E U V : Code) (a : Across D E)
    (u : Shell 7 D U) (v : Shell 7 E V) :
    Module.finrank (ZMod 2) (U ⊓ V : Code) = 7 ∧ Shell 5 U V :=
  by sorry

theorem symmetry_count (D : Code) (d : Optimal D) :
    Nat.card {f : Equiv.Perm Code // Supported D f} = 19998720 :=
  by sorry

theorem coordinate_iff (D : Code) (d : Optimal D) (f : Equiv.Perm Code) (s : Symmetry f) :
    Equivalent D (f D) ↔ ∃ p : Perm, ∀ C, Part D C → Carries C (f C) p :=
  by sorry

theorem distance_profile (D : Code) (d : Optimal D) :
    level 0 D = 1 ∧ level 1 D = 31 ∧ level 2 D = 620 ∧ level 3 D = 8215 ∧
      level 4 D = 46221 ∧ level 5 D = 56265 ∧ level 6 D = 17670 ∧ level 7 D = 1 :=
  by sorry

theorem second_split (D : Code) (d : Optimal D) :
    Nat.card {E : Code // Shell 2 D E ∧ overlap D E = 1} = 310 ∧
    Nat.card {E : Code // Shell 2 D E ∧ overlap D E = 2} = 310 ∧
    ∀ E, Shell 2 D E → overlap D E = 1 ∨ overlap D E = 2 :=
  by sorry

theorem unequal_intersections (D : Code) (d : Optimal D) :
    ¬ ∃ m : ℕ, ∀ E, Shell 2 D E → overlap D E = m :=
  by sorry

end
end ThreeWeight.Geometry
