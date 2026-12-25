module
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! The dimensions of the subspaces spanned by words of weight twelve.
All codes are binary linear subspaces with labelled coordinate positions. -/
@[expose] public section
namespace ThreeWeight.Ranks
open Finset
open scoped Classical
noncomputable section

abbrev F := ZMod 2
abbrev W (n : ℕ) := Fin n → F
abbrev Code (n : ℕ) := Submodule F (W n)
abbrev Form {n : ℕ} (C : Code n) := C →ₗ[F] F

variable {n : ℕ}

def wt (x : W n) := (univ.filter fun i => x i ≠ 0).card

def coordinate (C : Code n) (i : Fin n) : Form C where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mult (C : Code n) (f : Form C) : ℤ :=
  ((univ.filter fun i => coordinate C i = f).card : ℤ)

def collisions (C : Code n) : ℤ :=
  ((univ.filter fun p : Fin n × Fin n =>
    coordinate C p.1 + coordinate C p.2 = 0).card : ℤ)

def uniquePairs (C : Code n) : Prop :=
  ∀ f : Form C, (univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ coordinate C p.1 + coordinate C p.2 = f).card ≤ 1

def light (C D : Code n) : Prop := ∀ x ∈ C, 2 * wt x < n → x ∈ D

def window (C : Code n) : Prop :=
  ∀ x : C, x ≠ 0 → 12 ≤ wt x.val ∧ wt x.val ≤ 20

def weights (C : Code n) : Prop :=
  ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20

def zeros (C : Code n) :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun i : Fin n => ∀ x : C, x.val i = 0).card

def twelves (D : Code n) := Submodule.span F {w | w ∈ D ∧ wt w = 12}

def attained (C : Code n) (k r : ℕ) :=
  ∃ D : Code n, D ≤ C ∧ Module.finrank F D = k ∧ Module.finrank F (twelves D) = r

theorem projection (n : ℕ) (C D : Code n) (h : D ≤ C) (f : Form D) (j : ℤ) :
    2*j*mult D f + n ≤ collisions C + j*(j+1)*2^(Module.finrank F C - Module.finrank F D) :=
  by sorry

theorem light_multiplicity (n : ℕ) (C D : Code n) (h : D ≤ C) (l : light C D)
    (b : ℤ) (hb : 0 ≤ b) (wide : ∀ x : D, x ≠ 0 → (n:ℤ) - 2 * wt x.val ≤ b)
    (f : Form C) :
    (2:ℤ)^Module.finrank F C * (mult C f + mult C 0) ≤
    2 * ((2:ℤ)^Module.finrank F D * b + n - b) :=
  by sorry

theorem two_moments (n : ℕ) (C D : Code n) (h : D ≤ C) (l : light C D)
    (a b : ℤ) (wide : ∀ x : C, 2 * (wt x.val : ℤ) ≤ n+b)
    (bound : ∀ x : D, x ≠ 0 → ((n:ℤ) - 2 * wt x.val)^2 ≤ a) :
    (2:ℤ)^Module.finrank F C * (collisions C + b * mult C 0) ≤
    (2:ℤ)^Module.finrank F D * (a + b * mult D 0) + n^2 - a :=
  by sorry

theorem quotient (n : ℕ) (C D : Code n) (h : D ≤ C) (l : light C D)
    (a b j : ℤ) (hb : 0 ≤ b) (hj : 0 < j) (wide : ∀ x : C, 2 * (wt x.val : ℤ) ≤ n+b)
    (bound : ∀ x : D, x ≠ 0 → ((n:ℤ) - 2 * wt x.val)^2 ≤ a)
    (large : b ≤ 2*j*2^(Module.finrank F C - Module.finrank F D)) :
    (2:ℤ)^Module.finrank F C * (2*(n+b*mult C 0)-b*(j+1)) ≤
    2*(2^Module.finrank F D * a + n^2 - a) :=
  by sorry

theorem generate (n : ℕ) (C D : Code n) (h : D ≤ C)
    (r : ℕ) (rank : Module.finrank F C ≤ Module.finrank F D + r)
    (s : uniquePairs C) (b : ℤ) (wide : ∀ x : D, 2*(wt x.val : ℤ) ≤ n+b)
    (strict : (b+1)^2 < 4 * ((n : ℤ) - 2 * 2^r + b * mult D 0)) :
    Submodule.span F {x : D | 2 * wt x.val < n} = ⊤ :=
  by sorry

theorem drop_two (C D : Code 32) (h : D ≤ C) (l : light C D)
    (w : window C) (k : 6 ≤ Module.finrank F C)
    (gap : Module.finrank F D + 2 ≤ Module.finrank F C) :
    Module.finrank F C = 6 ∧ Module.finrank F D = 4 ∧ mult C 0 = 0 :=
  by sorry

theorem interval31 (C : Code 31) (w : window C) (k : 6 ≤ Module.finrank F C) :
    Module.finrank F C ≤ Module.finrank F (Submodule.span F {x | x ∈ C ∧ wt x < 16}) + 1 :=
  by sorry

theorem gap_at_five (D : Code 32) (w : weights D) (z : 0 < mult D 0) (h : Module.finrank F D = 5) :
    Module.finrank F (twelves D) ≠ 1 :=
  by sorry

theorem restrict_rank (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (S : Set V) (D : Submodule K V) (hs : S ⊆ D) (u v : ℕ)
    (hu : u ≤ Module.finrank K (Submodule.span K S))
    (hv : v + Module.finrank K (Submodule.span K S) ≤ Module.finrank K D) :
    ∃ E : Submodule K V, E ≤ D ∧ Module.finrank K E = u + v ∧
      Module.finrank K (Submodule.span K (S ∩ (E : Set V))) = u :=
  by sorry

theorem spectrum32 (C : Code 32) (w : weights C) (h : Module.finrank F C = 10) (k r : ℕ) :
    attained C k r ↔
    k ≤ 10 ∧ r ≤ k ∧ (k = 5 → zeros C = 1 → r ≠ 1) ∧
    (k = 6 → 4 + zeros C ≤ r) ∧ (k = 7 → 6 + zeros C ≤ r) ∧
    (8 ≤ k → r = k) :=
  by sorry

theorem threshold32 (C : Code 32) (w : weights C) (h : Module.finrank F C = 10) :
    (∀ D : Code 32, D ≤ C → 8 ≤ Module.finrank F D + zeros C → twelves D = D) ∧
    ∃ D : Code 32, D ≤ C ∧ Module.finrank F D + zeros C = 7 ∧ twelves D < D :=
  by sorry

theorem spectrum31 (C : Code 31) (d : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (h : Module.finrank F C = 10) (k r : ℕ) :
    attained C k r ↔
    k ≤ 10 ∧ r ≤ k ∧ (k = 5 → r ≠ 1) ∧ (k = 6 → 5 ≤ r) ∧
    (7 ≤ k → r = k) :=
  by sorry

theorem extremal31 (D : Code 31) (d : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (h : Module.finrank F D = 10) :
    ∃ C : Code 31, C ≤ D ∧ Module.finrank F C = 6 ∧
    Nat.card {x : C // wt x.val = 12} = 21 ∧ Nat.card {x : C // wt x.val = 16} = 25 ∧
    Nat.card {x : C // wt x.val = 20} = 17 ∧
    Module.finrank F (twelves C) = 5 ∧ twelves C < C :=
  by sorry

end
end ThreeWeight.Ranks
