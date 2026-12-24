module
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.GetD

/-!
Independent targets. All lengths refer to labelled positions, including any
zero and repeated columns. Distance is the minimum nonzero Hamming weight.
No claimed type is conditional on an enumerator or a classification list.
-/
@[expose] public section
namespace ThreeWeight.General
open Finset
open scoped Classical

abbrev Space (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)

def wt {n : ℕ} (w : Fin n → ZMod 2) : ℕ :=
  (univ.filter fun i => w i ≠ 0).card

namespace Base31

theorem forced (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) :
    ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20 := by sorry

end Base31
noncomputable section

namespace Sharp32

def ones : Fin 32 → ZMod 2 := fun _ => 1
def line : Space 32 := Submodule.span (ZMod 2) {ones}
def extension (C : Space 32) : Space 32 := C ⊔ line

def Equivalent (C D : Space 32) : Prop :=
  ∃ p : Equiv.Perm (Fin 32), ∀ w : Fin 32 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ D

end Sharp32
namespace Pad31

def Equivalent31 (C D : Space 31) : Prop :=
  ∃ p : Equiv.Perm (Fin 31), ∀ w : Fin 31 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ D

def Cyclic31 (C : Space 31) : Prop :=
  ∀ w : Fin 31 → ZMod 2, w ∈ C ↔ (fun i => w (i+1)) ∈ C

def order31 (C : Space 31) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin 31) //
    ∀ w : Fin 31 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ C}

def countAt31 (C : Space 31) (t : ℕ) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt x.val = t).card

def padWord : (Fin 31 → ZMod 2) →ₗ[ZMod 2] (Fin 32 → ZMod 2) where
  toFun w := Fin.snoc (α := fun _ => ZMod 2) w 0
  map_add' u v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Pi.add_apply, Fin.snoc_last, add_zero]
    · simp
  map_smul' a u := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Pi.smul_apply, Fin.snoc_last, smul_zero]
    · simp

def pad (C : Space 31) : Space 32 := (padWord.comp C.subtype).range

end Pad31
open Pad31 Sharp32
namespace Distance31

def far {n : ℕ} (C : Space n) : Prop :=
  ∀ x : C, x ≠ 0 → 12 ≤ wt x.val

def shorten (D : Space 32) : Space 31 := D.comap padWord

theorem optimal :
    (∀ C : Space 31, far C → Module.finrank (ZMod 2) C ≤ 10) ∧
    ∃ R : Fin 2 → Space 31,
      (∀ i, far (R i) ∧ Module.finrank (ZMod 2) (R i) = 10 ∧
        countAt31 (R i) 12 = 310 ∧ countAt31 (R i) 16 = 527 ∧ countAt31 (R i) 20 = 186) ∧
      (∀ i j, Equivalent31 (R i) (R j) → i = j) ∧
      ∀ C : Space 31, far C → Module.finrank (ZMod 2) C = 10 →
        ∃! i, Equivalent31 C (R i) := by sorry

theorem profile (C : Space 31) (hd : far C) (hk : Module.finrank (ZMod 2) C = 10) :
    countAt31 C 12 = 310 ∧ countAt31 C 16 = 527 ∧ countAt31 C 20 = 186 ∧
    (∀ i : Fin 31, ∃ x : C, x.val i ≠ 0) ∧
    (∀ i j : Fin 31, i ≠ j → ∃ x : C, x.val i ≠ x.val j) := by sorry

theorem parent_iff (C D : Space 31)
    (hc : far C) (kc : Module.finrank (ZMod 2) C = 10)
    (hd : far D) (kd : Module.finrank (ZMod 2) D = 10) :
    Equivalent31 C D ↔ Equivalent (extension (pad C)) (extension (pad D)) := by sorry

theorem unique_extension (C : Space 31) (hd : far C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    ∃! D : Space 32, far D ∧ Module.finrank (ZMod 2) D = 11 ∧ pad C ≤ D := by sorry

theorem labelled_bijection :
    ∃ e : {C : Space 31 // far C ∧ Module.finrank (ZMod 2) C = 10} ≃
      {D : Space 32 // far D ∧ Module.finrank (ZMod 2) D = 11},
      (∀ C, (e C).val = extension (pad C.val)) ∧
      (∀ D, (e.symm D).val = shorten D.val) := by sorry

theorem symmetry (C : Space 31) (hd : far C) (hk : Module.finrank (ZMod 2) C = 10) :
    order31 C = 155 ∧ ∃ p : Equiv.Perm (Fin 31),
      (∀ w : Fin 31 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ C) ∧
      orderOf p = 31 ∧ p.IsCycle ∧
      ∀ i j : Fin 31, ∃ k : ℕ, k < 31 ∧ (p ^ k) i = j := by sorry

theorem cyclic_classes :
    ∃ R : Fin 2 → Space 31,
      (∀ i, far (R i) ∧ Module.finrank (ZMod 2) (R i) = 10 ∧ Cyclic31 (R i)) ∧
      (∀ i j, Equivalent31 (R i) (R j) → i = j) ∧
      ∀ C : Space 31, far C → Module.finrank (ZMod 2) C = 10 →
        ∃! i, Equivalent31 C (R i) := by sorry

theorem labelled_per_class (C : Space 31) (hd : far C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    Nat.card {D : Space 31 // Equivalent31 C D} * 155 = Nat.factorial 31 := by sorry

theorem labelled_count :
    Nat.card {C : Space 31 // far C ∧ Module.finrank (ZMod 2) C = 10} * 155 =
      2 * Nat.factorial 31 := by sorry

end Distance31
open Distance31
namespace CyclicMass

theorem per_class (C : Space 31) (hd : far C) (hk : Module.finrank (ZMod 2) C = 10) :
    Nat.card {D : Space 31 // Equivalent31 C D ∧ Cyclic31 D} = 6 := by sorry

theorem all_cyclic :
    Nat.card {C : Space 31 // far C ∧ Module.finrank (ZMod 2) C = 10 ∧ Cyclic31 C} = 12 := by sorry

end CyclicMass
namespace Distance31

abbrev Word := Fin 31 → ZMod 2

def anti (y : Word) : Word := fun i => y i + 1

def neighbours (C : Space 31) (y : Word) (t : ℕ) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt (x.val + y) = t).card

variable {C : Space 31} (hd : far C) (hk : Module.finrank (ZMod 2) C = 10)

include hd hk in
theorem radius :
    (∀ y : Word, ∃ x : C, wt (x.val + y) ≤ 11) ∧
    (∃ y : Word, ∀ x : C, 11 ≤ wt (x.val + y)) := by sorry

include hd hk in
theorem deepest_iff (y : Word) :
    (∀ x : C, 11 ≤ wt (x.val + y)) ↔ anti y ∈ C := by sorry

theorem outer_distances (C : Space 31) (hd : far C) (hk : Module.finrank (ZMod 2) C = 10)
    (y : Word) (hy : ∀ x : C, 11 ≤ wt (x.val + y)) :
    neighbours C y 11 = 186 ∧ neighbours C y 15 = 527 ∧
      neighbours C y 19 = 310 ∧ neighbours C y 31 = 1 := by sorry

include hd hk in
theorem farthest_count :
    Nat.card {y : Word // ∀ x : C, 11 ≤ wt (x.val + y)} = 1024 := by sorry

end Distance31

namespace BinaryDual
variable {n : ℕ}

def dual (C : Space n) : Space n where
  carrier := {v | ∀ x : C, ∑ i, v i * x.val i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y a b z
    simp only [Pi.add_apply, add_mul, sum_add_distrib, a z, b z, add_zero]
  smul_mem' := by
    intro a v hv x
    change ∑ i, a * v i * x.val i = 0
    calc
      _ = ∑ i, a * (v i * x.val i) := sum_congr rfl fun i _ => mul_assoc _ _ _
      _ = a * ∑ i, v i * x.val i := (Finset.mul_sum _ _ _).symm
      _ = 0 := (congrArg (a * ·) (hv x)).trans (mul_zero a)

def weightCount (C : Space n) (k : ℕ) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt x.val = k).card

def kraw (n w k : ℕ) : ℤ :=
  ∑ r ∈ range (k+1), (w.choose r : ℤ) * ((n-w).choose (k-r) : ℤ) * (-1)^r

def checks (C : Space n) (T : Finset (Fin n)) : Prop :=
  ∀ x : C, ∑ i ∈ T, x.val i = 0

def blocksThrough (C : Space n) (d : ℕ) (T : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (univ.powersetCard d).filter fun S => T ⊆ S ∧ checks C S

def profile31 : List ℕ :=
  [1,0,0,0,0,186,806,2635,7905,18910,41602,85560,142600,195300,251100,301971,
   301971,251100,195300,142600,85560,41602,18910,7905,2635,806,186,0,0,0,0,1]

def profile32 : List ℕ :=
  [1,0,0,0,0,0,992,0,10540,0,60512,0,228160,0,446400,0,603942,
   0,446400,0,228160,0,60512,0,10540,0,992,0,0,0,0,0,1]

theorem macWilliams (C : Space n) [Fintype C] (k : ℕ) :
    (∑ x : C, kraw n (wt x.val) k) =
      (2 : ℤ)^Module.finrank (ZMod 2) C * weightCount (dual C) k := by sorry

theorem spectrum31 (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) (k : ℕ) :
    weightCount (dual C) k = profile31.getD k 0 := by sorry

theorem spectrum32 (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 11) (k : ℕ) :
    weightCount (dual C) k = profile32.getD k 0 := by sorry

theorem dual31 (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) :
    (∀ x : dual C, x ≠ 0 → 5 ≤ wt x.val) ∧
    (∃ x : dual C, wt x.val = 5) ∧ weightCount (dual C) 5 = 186 := by sorry

theorem dual32 (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 11) :
    (∀ x : dual C, x ≠ 0 → 6 ≤ wt x.val) ∧
    (∃ x : dual C, wt x.val = 6) ∧ weightCount (dual C) 6 = 992 := by sorry

theorem design31 (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) (T : Finset (Fin 31)) (ht : T.card = 2) :
    (blocksThrough C 5 T).card = 4 := by sorry

theorem design32 (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 11) (T : Finset (Fin 32)) (ht : T.card = 3) :
    (blocksThrough C 6 T).card = 4 := by sorry

def neighbours (D : Space n) (y : Fin n → ZMod 2) (k : ℕ) : ℕ :=
  letI : Fintype D := Fintype.ofFinite D
  (univ.filter fun x : D => wt (x.val + y) = k).card

theorem hamming (x y : Fin n → ZMod 2) :
    wt (x + y) = (univ.filter fun i => x i ≠ y i).card := by sorry

theorem packing31 (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) (y : Fin 31 → ZMod 2) :
    let N := neighbours (dual C) y
    N 3 + N 2 + 5 * N 1 + 5 * N 0 = 5 := by sorry

theorem packing32 (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 11) (y : Fin 32 → ZMod 2) :
    let N := neighbours (dual C) y
    N 4 + 8 * N 3 + 10 * N 2 + 40 * N 1 + 40 * N 0 = 40 := by sorry

theorem radius31 (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) :
    (∀ y : Fin 31 → ZMod 2, ∃ x : dual C, wt (x.val + y) ≤ 3) ∧
    (∃ y : Fin 31 → ZMod 2, ∀ x : dual C, 3 ≤ wt (x.val + y)) ∧
    (∀ y : Fin 31 → ZMod 2, (∀ x : dual C, 3 ≤ wt (x.val + y)) →
      neighbours (dual C) y 3 = 5) := by sorry

theorem radius32 (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 11) :
    (∀ y : Fin 32 → ZMod 2, ∃ x : dual C, wt (x.val + y) ≤ 4) ∧
    (∃ y : Fin 32 → ZMod 2, ∀ x : dual C, 4 ≤ wt (x.val + y)) ∧
    (∀ y : Fin 32 → ZMod 2, (∀ x : dual C, 4 ≤ wt (x.val + y)) →
      neighbours (dual C) y 4 = 40) := by sorry

end BinaryDual
end
end ThreeWeight.General
