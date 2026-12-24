module
public import Sieve32Outer
public import Sieve32Penultimate

/-! Binary linear codes of dimension ten with a position missed by every
word of weight twelve. All coordinates are permutable, including the missed
position. The length-31 statements need no specified position or weight set. -/
@[expose] public section
namespace ThreeWeight.Missed
open Finset
open scoped Classical
noncomputable section

abbrev W (n : ℕ) := Fin n → ZMod 2
abbrev Code (n : ℕ) := Submodule (ZMod 2) (W n)

def wt {n : ℕ} (w : W n) := (univ.filter fun i => w i ≠ 0).card
def far {n : ℕ} (C : Code n) := ∀ x : C, x ≠ 0 → 12 ≤ wt x.val
def ten {n : ℕ} (C : Code n) := Module.finrank (ZMod 2) C = 10

def gap (C : Code 32) (i : Fin 32) : Prop := ∀ w ∈ C, wt w = 12 → w i = 0
def Family (C : Code 32) : Prop := far C ∧ ten C ∧ ∃ i, gap C i

def Carries (C D : Code 32) (p : Equiv.Perm (Fin 32)) :=
  ∀ w : W 32, w ∈ C ↔ (fun i => w (p i)) ∈ D

def Equivalent (C D : Code 32) := ∃ p, Carries C D p
def order (C : Code 32) := Nat.card {p // Carries C C p}

def ZeroCol (C : Code 32) := ∃ i, ∀ w ∈ C, w i = 0
def Repeated (C : Code 32) := ∃ i j, i ≠ j ∧ ∀ w ∈ C, w i = w j
def Projective (C : Code 32) :=
  (∀ i : Fin 32, ∃ x : C, x.val i ≠ 0) ∧
  (∀ i j : Fin 32, i ≠ j → ∃ x : C, x.val i ≠ x.val j)

def Triple (C : Code 32) :=
  ∃ a b c : Fin 32, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ w ∈ C, w a = w b + w c

def PairAt (C : Code 32) (i : Fin 32) (p : Fin 32 × Fin 32) :=
  p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i ∧ ∀ w ∈ C, w i = w p.1 + w p.2

def countAt (C : Code 32) (t : ℕ) :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt x.val = t).card

def Counts (C : Code 32) (a b c d e f : ℕ) :=
  countAt C 12 = a ∧ countAt C 13 = b ∧ countAt C 16 = c ∧
  countAt C 17 = d ∧ countAt C 20 = e ∧ countAt C 21 = f

def one : W 32 := fun _ => 1
def unit (i : Fin 32) : W 32 := fun j => if j = i then 1 else 0

def AtLeast {n : ℕ} (C : Code n) (y : W n) (d : ℕ) : Prop :=
  ∀ x : C, d ≤ wt (x.val + y)

def Exact {n : ℕ} (C : Code n) (y : W n) (d : ℕ) : Prop :=
  AtLeast C y d ∧ ∃ x : C, wt (x.val + y) = d

def R (C : Code 32) := if ZeroCol C then 12 else 11
def N (C : Code 32) := if ZeroCol C then 1 else if Repeated C then 3 else 2

def anti (y : W 31) : W 31 := fun i => y i + 1

abbrev Index := Bool × Fin 10

def Pattern (r : Index → Code 32) : Prop :=
  (∀ C, Family C ↔ ∃! j, Equivalent C (r j)) ∧
  ∀ j : Index, Family (r j) ∧
    (ZeroCol (r j) ↔ j.2 = 0) ∧ (Repeated (r j) ↔ j.2 = 3) ∧
    (Projective (r j) ↔ j.2 ≠ 0 ∧ j.2 ≠ 3) ∧
    (Triple (r j) ↔ j.2 = 5 ∨ j.2 = 7 ∨ j.2 = 8) ∧
    order (r j) = ![155,5,5,10,1,1,1,1,1,1] j.2

private theorem at_end (C : Code 32) (h : Family C) (y : W 32) :
    AtLeast C y (R C) ↔ ThreeWeight.General.Mass32.distance C y =
    ThreeWeight.General.Mass32.distance C ThreeWeight.General.Sharp32.ones := by
  obtain ⟨a,b,_⟩ := ThreeWeight.General.Sieve32.outer C h
  change ThreeWeight.General.Mass32.distance C ThreeWeight.General.Sharp32.ones = R C at b
  constructor
  · intro l
    exact le_antisymm (a y)
      (b.le.trans ((ThreeWeight.General.Deep32.dist_ge _ _ _).mpr l))
  · intro z
    exact (ThreeWeight.General.Deep32.dist_ge _ _ _).mp (z.trans b).ge

theorem classification :
    ∃ r, Pattern r :=
  by
  refine ⟨ThreeWeight.General.Mark32.rep,ThreeWeight.General.Mark32.class_iff,?_⟩
  intro j
  have g := ThreeWeight.General.Sharp32.Equivalent.refl (ThreeWeight.General.Mark32.rep j)
  obtain ⟨z,t,k⟩ := ThreeWeight.General.Mark32.kind j _ g
  exact ⟨ThreeWeight.General.Mark32.valid j,z,t,k,ThreeWeight.General.Bisect32.triple_shape j _ g,
    (ThreeWeight.General.Mark32.model_order j.1 j.2).trans (ThreeWeight.General.Mark32.size_formula j.2)⟩

theorem gap_iff (C : Code 32) (d : far C) (k : ten C) (i : Fin 32) :
    gap C i ↔ ∀ w ∈ C, w i = 0 ↔ wt w % 2 = 0 :=
  ThreeWeight.General.Pin32.uncovered_iff C d k i

theorem positions (C : Code 32) (h : Family C) :
    Nat.card {i : Fin 32 // gap C i} = if Repeated C then 2 else 1 :=
  ThreeWeight.General.Bisect32.number_uncovered C h

theorem triple_test (C : Code 32) (h : Family C) (i : Fin 32) (g : gap C i) :
    Triple C ↔ ∃! p, PairAt C i p :=
  ThreeWeight.General.Bisect32.pair_test h g

theorem mass :
    Nat.card {C : Code 32 // Family C} * 155 = 2017 * Nat.factorial 32 :=
  ThreeWeight.General.Mark32.labelled

theorem mass_by_type :
    Nat.card {C : Code 32 // Family C ∧ ZeroCol C} * 155 = 2 * Nat.factorial 32 ∧
    Nat.card {C : Code 32 // Family C ∧ Repeated C} * 155 = 31 * Nat.factorial 32 ∧
    Nat.card {C : Code 32 // Family C ∧ Projective C} * 155 = 1984 * Nat.factorial 32 :=
  ThreeWeight.General.Mark32.labelled_types

theorem mass_by_triple :
    Nat.card {C : Code 32 // Family C ∧ Triple C} * 155 = 930 * Nat.factorial 32 ∧
    Nat.card {C : Code 32 // Family C ∧ Projective C ∧ ¬Triple C} * 155 =
      1054 * Nat.factorial 32 :=
  ThreeWeight.General.Bisect32.triple_mass

theorem weights (C : Code 32) (h : Family C) (w : W 32) (hw : w ∈ C) :
    wt w = 0 ∨ wt w = 12 ∨ wt w = 13 ∨ wt w = 16 ∨ wt w = 17 ∨
    wt w = 20 ∨ wt w = 21 :=
  ThreeWeight.General.Bisect32.all_weights C h w hw

theorem enumerator (C : Code 32) (h : Family C) :
    (ZeroCol C ∧ Counts C 310 0 527 0 186 0) ∨
    (Repeated C ∧ Counts C 190 120 255 272 66 120) ∨
    (Projective C ∧ Triple C ∧ Counts C 158 152 255 272 98 88) ∨
    (Projective C ∧ ¬Triple C ∧ Counts C 150 160 271 256 90 96) :=
  ThreeWeight.General.Bisect32.inventory C h

theorem radius (C : Code 32) (h : Family C) :
    (∀ y : W 32, ∃ x : C, wt (x.val + y) ≤ R C) ∧ Exact C one (R C) :=
  by
  obtain ⟨a,b,_⟩ := ThreeWeight.General.Sieve32.outer C h
  change ThreeWeight.General.Mass32.distance C ThreeWeight.General.Sharp32.ones = R C at b
  constructor
  · intro y
    obtain ⟨x,e⟩ := ThreeWeight.General.Mass32.nearest C y
    exact ⟨x,e.le.trans ((a y).trans_eq b)⟩
  · obtain ⟨x,e⟩ := ThreeWeight.General.Mass32.nearest C one
    exact ⟨(ThreeWeight.General.Deep32.dist_ge _ _ _).mp b.ge,x,e.trans b⟩

theorem farthest (C : Code 32) (h : Family C) (y : W 32) :
    AtLeast C y (R C) ↔ y + one ∈ C ∨
      (¬ZeroCol C ∧ ∃ i, gap C i ∧ y + one + unit i ∈ C) :=
  (at_end C h y).trans ((ThreeWeight.General.Sieve32.outer C h).2.2.1 y)

theorem farthest_count (C : Code 32) (h : Family C) :
    Nat.card {y : W 32 // AtLeast C y (R C)} = N C * 1024 :=
  by
  exact (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (at_end C h))).trans
    (ThreeWeight.General.Sieve32.outer C h).2.2.2

theorem last_pair (D : Code 31) (d : far D) (k : ten D) (y : W 31) :
    AtLeast D y 10 ↔ ∃ x : D, wt (x.val + anti y) ≤ 1 :=
  ThreeWeight.General.Sieve32.last_pair d k y

theorem penultimate (D : Code 31) (d : far D) (k : ten D) (y : W 31) :
    Exact D y 10 ↔ ∃ x : D, wt (x.val + anti y) = 1 :=
  ThreeWeight.General.Sieve32.ten_iff d k y

theorem layer_count (D : Code 31) (d : far D) (k : ten D) :
    Nat.card {y : W 31 // Exact D y 10} = 31 * 1024 :=
  ThreeWeight.General.Sieve32.ten_count d k

end
end ThreeWeight.Missed
