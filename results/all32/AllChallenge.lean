module
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Factorial.Basic

/-! Independent challenge. A code is a subspace of the full space of
binary words. Coordinate equivalence never deletes a zero position. The
extension family is defined using the all-ones word. The final distance-only
classification proves this membership. No classification table,
generator matrix or predicate for passing a certificate is part of this task. -/

@[expose] public section
namespace ThreeWeight.General
open Finset
open scoped Classical

abbrev Space (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)

def wt {n : ℕ} (w : Fin n → ZMod 2) : ℕ :=
  (univ.filter fun i => w i ≠ 0).card

def PairSumsDistinct (C : Space n) : Prop :=
  ∀ a b c d : Fin n, a < b → c < d →
    (∀ w : C, w.val a + w.val b = w.val c + w.val d) → a = c ∧ b = d

theorem square_bound (C : Space n) (hn : 2 < n)
    (hw : ∀ w : C, w ≠ 0 →
      (n : ℤ) - 2 * wt w.val = 0 ∨ ((n : ℤ) - 2 * wt w.val)^2 = 2 * n) :
    2 ^ Module.finrank (ZMod 2) C ≤ n ^ 2 ∧
      (2 ^ Module.finrank (ZMod 2) C = n ^ 2 ↔ PairSumsDistinct C) := by sorry

theorem length32_pair_criterion (C : Space 32)
    (hw : ∀ w : C, w ≠ 0 → wt w.val = 12 ∨ wt w.val = 16 ∨ wt w.val = 20) :
    Module.finrank (ZMod 2) C = 10 ↔ PairSumsDistinct C := by sorry

namespace Sharp32

def Allowed (C : Space 32) : Prop :=
  ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20

def Projective (C : Space 32) : Prop :=
  (∀ i : Fin 32, ∃ x : C, x.val i ≠ 0) ∧
  (∀ i j : Fin 32, i ≠ j → ∃ x : C, x.val i ≠ x.val j)

def AllThree (C : Space 32) : Prop :=
  (∃ x : C, wt x.val = 12) ∧ (∃ x : C, wt x.val = 16) ∧ (∃ x : C, wt x.val = 20)

theorem optimal :
    (∀ C : Space 32, Allowed C → Module.finrank (ZMod 2) C ≤ 10) ∧
    ∃ C : Space 32, Allowed C ∧ Module.finrank (ZMod 2) C = 10 ∧
      Projective C ∧ AllThree C := by sorry

noncomputable section
def zeros (C : Space 32) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun i : Fin 32 => ∀ x : C, x.val i = 0).card

def countAt (C : Space 32) (t : ℕ) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt x.val = t).card

def Realizes (C : Space 32) (z a b c : ℕ) : Prop :=
  zeros C = z ∧ countAt C 12 = a ∧ countAt C 16 = b ∧ countAt C 20 = c

def ones : Fin 32 → ZMod 2 := fun _ => 1

def line : Space 32 := Submodule.span (ZMod 2) {ones}

def extension (C : Space 32) : Space 32 := C ⊔ line

/-- The sum equality in particular implies that E lies in D. -/
def IsComplement (D E : Space 32) : Prop :=
  Disjoint E line ∧ extension E = D

/-- The all-ones word belongs to D. Apart from zero and this word,
only the three indicated weights may occur. -/
def ExtendedAllowed (D : Space 32) : Prop :=
  ones ∈ D ∧ ∀ x : D, x ≠ 0 → x.val ≠ ones →
    wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20

def ComplementCounts (D : Space 32) : Prop :=
  (∀ E : Space 32, IsComplement D E → Allowed E ∧ Module.finrank (ZMod 2) E = 10) ∧
  Nat.card {E : Space 32 // IsComplement D E} = 1024 ∧
  Nat.card {E : Space 32 // IsComplement D E ∧ zeros E = 1} = 32 ∧
  Nat.card {E : Space 32 // IsComplement D E ∧ zeros E = 0} = 992

def ExtendedSpectrum (D : Space 32) : Prop :=
  countAt D 0 = 1 ∧ countAt D 12 = 496 ∧ countAt D 16 = 1054 ∧
    countAt D 20 = 496 ∧ countAt D 32 = 1

def Equivalent (D E : Space 32) : Prop :=
  ∃ p : Equiv.Perm (Fin 32), ∀ w : Fin 32 → ZMod 2, w ∈ D ↔ (fun i => w (p i)) ∈ E

theorem spectrum (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    Realizes C 0 246 527 250 ∨ Realizes C 1 310 527 186 := by sorry

theorem extension_spec (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    ExtendedAllowed (extension C) ∧ Module.finrank (ZMod 2) (extension C) = 11 := by sorry

theorem selfComplementary (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) : ComplementCounts D := by sorry

theorem extended_spectrum (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) : ExtendedSpectrum D := by sorry

theorem complement_iff (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) (E : Space 32) :
    IsComplement D E ↔ E ≤ D ∧ Allowed E ∧ Module.finrank (ZMod 2) E = 10 := by sorry

theorem two_parents :
    ∃ D D' : Space 32, ExtendedAllowed D ∧ Module.finrank (ZMod 2) D = 11 ∧
    ExtendedAllowed D' ∧ Module.finrank (ZMod 2) D' = 11 ∧ ¬ Equivalent D D' ∧
    ∀ E : Space 32, ExtendedAllowed E → Module.finrank (ZMod 2) E = 11 →
      Equivalent E D ∨ Equivalent E D' := by sorry

theorem equivalence_criterion (C E : Space 32)
    (hc : Allowed C) (_kc : Module.finrank (ZMod 2) C = 10)
    (he : Allowed E) (ke : Module.finrank (ZMod 2) E = 10) :
    Equivalent C E ↔ Equivalent (extension C) (extension E) ∧ zeros C = zeros E := by sorry

theorem four_classes :
    ∃ R : Fin 4 → Space 32,
      (∀ i, Allowed (R i) ∧ Module.finrank (ZMod 2) (R i) = 10 ∧ zeros (R i) = i.val % 2) ∧
      (∀ i j, Equivalent (R i) (R j) → i = j) ∧
      ∀ C : Space 32, Allowed C → Module.finrank (ZMod 2) C = 10 →
        ∃! i, Equivalent C (R i) := by sorry

theorem class_size (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) (C : Space 32) (hc : IsComplement D C) :
    Nat.card {E : Space 32 // IsComplement D E ∧ Equivalent E C} =
      if zeros C = 0 then 992 else 32 := by sorry

end
end Sharp32

namespace Parent32
open Sharp32

theorem short_optimal :
    (∀ C : Space 19, (∀ x : C, x ≠ 0 → 6 ≤ wt x.val) →
      Module.finrank (ZMod 2) C ≤ 9) ∧
    ∃ C : Space 19, (∀ x : C, x ≠ 0 → 6 ≤ wt x.val) ∧
      Module.finrank (ZMod 2) C = 9 ∧ (∃ x : C, wt x.val = 6) := by sorry

theorem forced (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    ExtendedAllowed D := by sorry

theorem optimal_parents :
    (∀ D : Space 32, (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) →
      Module.finrank (ZMod 2) D ≤ 11) ∧
    ∃ R : Fin 2 → Space 32,
      (∀ i, (∀ x : R i, x ≠ 0 → 12 ≤ wt x.val) ∧
        Module.finrank (ZMod 2) (R i) = 11 ∧ (∃ x : R i, wt x.val = 12)) ∧
      (∀ i j, Equivalent (R i) (R j) → i = j) ∧
      ∀ D : Space 32, (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) →
        Module.finrank (ZMod 2) D = 11 → ∃! i, Equivalent D (R i) := by sorry

end Parent32

namespace Group32
open Sharp32
noncomputable section

/-- The cardinality counts every permutation preserving membership
in both directions. -/
def order (C : Space 32) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin 32) //
    ∀ w : Fin 32 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ C}

theorem parent_automorphisms (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val) (hk : Module.finrank (ZMod 2) D = 11) :
    order D = 4960 := by sorry

theorem complement_automorphisms (C : Space 32) (hc : Allowed C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    order C = if zeros C = 0 then 5 else 155 := by sorry

theorem parent_count :
    Nat.card {D : Space 32 // (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) ∧
      Module.finrank (ZMod 2) D = 11} * 4960 = 2 * Nat.factorial 32 := by sorry

theorem complement_count (z : Fin 2) :
    Nat.card {C : Space 32 // Allowed C ∧ Module.finrank (ZMod 2) C = 10 ∧ zeros C = z.val} *
      (if z.val = 0 then 5 else 155) = 2 * Nat.factorial 32 := by sorry

theorem same_group :
    ∃ D E : Space 32,
      (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) ∧ Module.finrank (ZMod 2) D = 11 ∧
      (∀ x : E, x ≠ 0 → 12 ≤ wt x.val) ∧ Module.finrank (ZMod 2) E = 11 ∧
      ¬ Equivalent D E ∧
      ∀ p : Equiv.Perm (Fin 32),
        (∀ w : Fin 32 → ZMod 2, w ∈ D ↔ (fun i => w (p i)) ∈ D) ↔
        (∀ w : Fin 32 → ZMod 2, w ∈ E ↔ (fun i => w (p i)) ∈ E) := by sorry

end
end Group32
end ThreeWeight.General
