module
public import Rebuild32Designs
public import Rebuild32Four
public import Rebuild32Coset
public import Fold32Sharp
public import Fold32Odd

/-! Recovering a binary code from its words of least positive weight.
Words use fixed coordinates. Isomorphism allows an arbitrary permutation. -/
@[expose] public section
namespace ThreeWeight.Recovery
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

def countAt (C : Code 32) (t : ℕ) :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt x.val = t).card


def energy {n : ℕ} (C : Code n) : ℤ :=
  letI : Fintype C := Fintype.ofFinite C
  ∑ x : C, ((n : ℤ) - 2 * (wt x.val : ℤ) - (if wt x.val % 2 = 0 then 1 else -1)) ^ 2

def parity {n : ℕ} (C : Code n) (i : Fin n) :=
  ∀ w ∈ C, w i = 0 ↔ wt w % 2 = 0

def separated {n : ℕ} (C : Code n) (i : Fin n) :=
  ∀ j k : Fin n, j < k → (∀ x : C, x.val j = x.val k) → j = i ∨ k = i

def Collapsed (C : Code 32) :=
  countAt C 12 + countAt C 13 = 310 ∧
  countAt C 16 + countAt C 17 = 527 ∧
  countAt C 20 + countAt C 21 = 186

def low (C : Code 32) := {w | w ∈ C ∧ wt w = 12}
def H (C : Code 32) := Submodule.span (ZMod 2) (low C)
def extend (C : Code 32) (y : W 32) := H C ⊔ Submodule.span (ZMod 2) {y}
def parents (C : Code 32) :=
  Nat.card {D : Code 32 // far D ∧ Module.finrank (ZMod 2) D = 11 ∧
    extend C (fun _ => 1) ≤ D}

def Same (C D : Code 32) (p : Equiv.Perm (Fin 32)) :=
  ∀ w : W 32, w ∈ low C ↔ (fun i => w (p i)) ∈ low D
def Diagram (C D : Code 32) := ∃ p, Same C D p
def symmetry (C : Code 32) := Nat.card {p // Same C C p}

def twice (C : Code 32) (s : Finset (Fin 32)) : Prop :=
  ∃ x y : W 32, x ≠ y ∧ ∀ w : W 32,
    (w ∈ low C ∧ ∀ i ∈ s, w i ≠ 0) ↔ w = x ∨ w = y

def q (C : Code 32) := ((powersetCard 4 (univ : Finset (Fin 32))).filter (twice C)).card
def copies (C : Code 32) := Nat.card {E : Code 32 // Family E ∧ low C = low E}
def mass (n : ℕ) :=
  Nat.card {S : Set (W 32) // Nat.card {C : Code 32 // Family C ∧ low C = S} = n}

def Exact (C : Code 32) (y : W 32) (d : ℕ) : Prop :=
  (∀ x : C, d ≤ wt (x.val + y)) ∧ ∃ x : C, wt (x.val + y) = d

def deepest (C : Code 32) (i : ℕ) :=
  {u : (W 32) ⧸ H C // ∃ y : W 32, (H C).mkQ y = u ∧ Exact (H C) y i}

def Leaders (C : Code 32) (y : W 32) :=
  Nat.card {w : W 32 // (H C).mkQ w = (H C).mkQ y ∧ wt w = 13}

def entries : Fin 19 → ℕ × ℕ × ℕ :=
  ![(155,1,155),(310,1,155),(4285,2,20),(4655,2,20),(9356,2,2),
    (9398,2,2),(9417,2,2),(9430,2,2),(9451,2,2),(9493,2,2),
    (10050,2,5),(10114,1,1),(10240,1,5),(10264,1,1),(10277,1,1),
    (10289,1,1),(10311,1,1),(10474,1,1),(10615,1,5)]

def row (i : Fin 19) (C : Code 32) :=
  Family C ∧ (q C, copies C, symmetry C) = entries i

set_option maxHeartbeats 2400000
open ThreeWeight.General.Deep32 (cells)
open ThreeWeight.General.Mass32 (distance)
open ThreeWeight.General.Rebuild32
open ThreeWeight.General.Mark32 (Idx)

private theorem exact_iff (C : Code 32) (y : W 32) (d : ℕ) :
    Exact C y d ↔ distance C y = d := by
  have h := ThreeWeight.General.Deep32.dist_ge C y d
  constructor
  · rintro ⟨l,x,e⟩
    exact le_antisymm ((ThreeWeight.General.Mass32.distance_le C y x).trans e.le)
      (h.mpr l)
  · intro z
    obtain ⟨x,e⟩ := ThreeWeight.General.Mass32.nearest C y
    exact ⟨h.mp z.ge,x,e.trans z⟩

private theorem reach (C : Code 32) (y : W 32) (d : ℕ) :
    (∃ x : C, wt (x.val + y) ≤ d) ↔ distance C y ≤ d := by
  constructor
  · rintro ⟨x,h⟩
    exact (ThreeWeight.General.Mass32.distance_le C y x).trans h
  · intro h
    obtain ⟨x,e⟩ := ThreeWeight.General.Mass32.nearest C y
    exact ⟨x,e.le.trans h⟩

private theorem deep_eq (C : Code 32) (d : ℕ) :
    deepest C d = cells (H C) (fun y => distance (H C) y = d) := by
  unfold deepest cells
  simp only [exact_iff]

private def profile (x : Idx) :=
  (Q2.value x, (if multi x.2 then 2 else 1 : ℕ), table x.2)

private theorem by_index (C : Code 32) (x : Idx)
    (h : Equivalent C (ThreeWeight.General.Mark32.rep x)) :
    (q C, copies C, symmetry C) = profile x := by
  apply congrArg₂ Prod.mk (Q2.lookup x h)
  refine congrArg₂ Prod.mk ?_ (sym_table x h)
  change ThreeWeight.General.Rebuild32.copies C = _
  rw [copies_table x h]
  by_cases b : multi x.2 <;> simp only [b,ite_true,ite_false]
theorem character_test (n : ℕ) (C : Code n) (h : n % 2 = 0) (k : ℕ) :
    energy C = ((n : ℤ) - 1) * 2 ^ k ↔
    Module.finrank (ZMod 2) C = k ∧ ∃ i, parity C i ∧ separated C i :=
  ThreeWeight.General.Fold32.even_energy_iff C h k

theorem odd_failure :
    ∃ C D : Code 5, (∀ i : Fin 5, ∃ x : C, x.val i ≠ 0) ∧
    (∀ i : Fin 5, ∃ x : D, x.val i ≠ 0) ∧
    Module.finrank (ZMod 2) C = 1 ∧ Module.finrank (ZMod 2) D = 2 ∧
    energy C = 32 ∧ energy D = 32 :=
  ThreeWeight.General.Fold32.odd_full_support_example

theorem criterion (C : Code 32) :
    Family C ↔ far C ∧ energy C = 31744 :=
  ThreeWeight.General.Fold32.family_iff_distance_energy C

theorem recognition (C : Code 32) (d : far C) (k : ten C) :
    ((∃ i, gap C i) ↔ Collapsed C) ∧ (Collapsed C ↔ energy C = 31744) ∧
    (energy C = 31744 ↔ energy C < 33792) :=
  ThreeWeight.General.Fold32.recognition C d k

theorem strict_cutoff :
    ∃ C : Code 32, Projective C ∧ ten C ∧ far C ∧
    (∃ x : C, wt x.val = 12) ∧ energy C = 33792 ∧ (∀ i, ¬gap C i) ∧ ¬Family C :=
  ThreeWeight.General.Fold32.cutoff_example

theorem strict_distance :
    ∃ D : Code 32, Projective D ∧ ten D ∧ energy D = 31744 ∧
    (∀ y : D, y ≠ 0 → 11 ≤ wt y.val) ∧ (∃ y : D, wt y.val = 11) ∧ ¬Collapsed D ∧ ¬Family D :=
  ThreeWeight.General.Fold32.distance_eleven_example

theorem span (C : Code 32) (h : Family C) :
    ∀ w : W 32, w ∈ H C ↔ w ∈ C ∧ wt w % 2 = 0 :=
  span_low C h

theorem dimension (C : Code 32) (h : Family C) :
    Module.finrank (ZMod 2) (H C) = if ZeroCol C then 10 else 9 :=
  finrank_span_low C h

theorem classification :
    ∃ r : Fin 19 → Code 32, (∀ i, Family (r i)) ∧
    (∀ i j, Diagram (r i) (r j) → i = j) ∧ ∀ C, Family C → ∃ i, Diagram C (r i) :=
  nineteen

theorem scalar_test (C D : Code 32) (h : Family C) (k : Family D) :
    Diagram C D ↔ q C = q D :=
  Q2.complete h k

theorem spectrum (C : Code 32) (h : Family C) :
    ∃ i, row i C :=
  by
  obtain ⟨x,f⟩ := ThreeWeight.General.Mark32.covers C h
  obtain ⟨i,t⟩ := (by decide +kernel : ∀ y : Idx, ∃ i, profile y = entries i) x
  exact ⟨i,h,(by_index C x f).trans t⟩

theorem realization (i : Fin 19) :
    ∃ C, row i C :=
  by
  obtain ⟨x,t⟩ := (by decide +kernel : ∀ j : Fin 19, ∃ y : Idx, profile y = entries j) i
  have e := ThreeWeight.General.Sharp32.Equivalent.refl (ThreeWeight.General.Mark32.rep x)
  exact ⟨_,ThreeWeight.General.Mark32.valid x,(by_index _ x e).trans t⟩

theorem inequivalent (C : Code 32) (h : Family C) :
    (∃ D, Family D ∧ low C = low D ∧ ¬Equivalent C D) ↔ q C = 10050 :=
  Q2.exceptional h

theorem multiplicity (C : Code 32) (h : Family C) :
    copies C = if Repeated C ∨ Triple C ∨ q C = 10050 then 2 else 1 :=
  by
  obtain ⟨x,f⟩ := ThreeWeight.General.Mark32.covers C h
  have e : Ambiguous C ↔ Repeated C ∨ Triple C ∨ q C = 10050 := by
    have b := (alt_not_equiv x f).symm.trans (Q2.exceptional h)
    exact (ambiguous_iff x f).trans (or_congr Iff.rfl (or_congr Iff.rfl b))
  change ThreeWeight.General.Rebuild32.copies C = _
  rw [copies_value h]
  by_cases t : Ambiguous C
  · rw [ite_eq_left t,ite_eq_left (e.mp t)]
  · rw [ite_eq_right t,ite_eq_right (mt e.mpr t)]

theorem parent_count (C : Code 32) (h : Family C) :
    copies C = parents C :=
  copies_eq h

theorem unique_mass :
    mass 1 * 155 = 994 * Nat.factorial 32 :=
  single_mass

theorem ambiguous_mass :
    mass 2 * 310 = 1023 * Nat.factorial 32 :=
  double_mass

theorem span_cover (C : Code 32) (h : Family C) (z : ¬ ZeroCol C) :
    (∀ y, ∃ x : H C, wt (x.val + y) ≤ 13) ∧ ∃ y, Exact (H C) y 13 :=
  by
  simp only [reach,exact_iff]
  exact coset_radius h z

theorem deep_iff (C : Code 32) (h : Family C) (z : ¬ ZeroCol C) (y : W 32) :
    Exact (H C) y 13 ↔ Family (extend C y) ∧
    low C = low (extend C y) ∧ y ∉ H C :=
  (exact_iff _ _ _).trans (coset_exact h z y)

theorem deep_counts (C : Code 32) (h : Family C) (z : ¬ ZeroCol C) :
    Nat.card (deepest C 13) = copies C ∧
    Nat.card {y : W 32 // Exact (H C) y 13} = 512 * copies C :=
  by
  simp only [deep_eq,exact_iff]
  exact ⟨coset_classes h z,coset_count h z⟩

theorem leaders (C : Code 32) (h : Family C) (z : ¬ ZeroCol C) (y : W 32) (l : Exact (H C) y 13) :
    Leaders C y = if Repeated C then 120 else if Triple C then 152 else 160 :=
  (coset_representatives h z y ((exact_iff _ _ _).mp l)).trans (coset_weight h z)

theorem all_leaders (C : Code 32) (h : Family C) (z : ¬ ZeroCol C) :
    Nat.card {y : W 32 // Exact (H C) y 13 ∧ wt y = 13} = copies C * countAt C 13 :=
  by
  simp only [exact_iff]
  exact coset_all_leaders h z

theorem zero_case (C : Code 32) (h : Family C) (z : ZeroCol C) :
    H C = C ∧ (∀ y, ∃ x : H C, wt (x.val + y) ≤ 12) ∧
    Exact (H C) (fun _ => 1) 12 ∧ Nat.card (deepest C 12) = 1 ∧
    Nat.card {y : W 32 // Exact (H C) y 12} = 1024 :=
  by
  obtain ⟨e,all,one⟩ := coset_zero h z
  obtain ⟨n,b⟩ := coset_zero_count h z
  simp only [reach,exact_iff,deep_eq]
  exact ⟨e,all,one,b,n⟩

end
end ThreeWeight.Recovery
