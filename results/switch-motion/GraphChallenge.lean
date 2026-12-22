module
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.FieldTheory.Finiteness

@[expose] public section
namespace DiscreteTheory.Motion
open scoped Classical
noncomputable section
variable {G C : Type*} [AddCommGroup G]

def Preserves (A : G → C) (π : G → G) : Prop :=
  Function.Bijective π ∧ ∀ x y, A (π x + π y) = A (x+y)
def flip (u : G) (f : G → Bool) (x : G) : G := if f x then x+u else x
def spanAt (A : G → C) (u : G) : AddSubgroup G :=
  AddSubgroup.closure {w | w = u ∨ A (w+u) ≠ A w}
def onBlock (H : AddSubgroup G) (a z : G) : Bool := decide (z+a ∈ H)
def Affine (π : G → G) : Prop := ∀ x y, π (x+y) + π 0 = π x + π y

theorem criterion (binary : ∀ x : G, x+x=0) (A : G → C) (u : G) (f : G → Bool) :
    Preserves A (flip u f) ↔ ∀ d ∈ spanAt A u, ∀ x, f (x+d) = f x := by sorry

section
variable [Fintype G]

def moved (π : G → G) : Finset G := Finset.univ.filter fun x => π x ≠ x
def corr (g : G → ℤ) (u : G) : ℤ := ∑ x, g x * g (x+u)

end

theorem minimum (binary : ∀ x : G, x+x=0) [Fintype G] (A : G → C) {u : G} (ne : u ≠ 0) :
    IsLeast {n : ℕ | ∃ f : G → Bool, Preserves A (flip u f) ∧
      (∃ z, flip u f z ≠ z) ∧ (moved (flip u f)).card = n} (Fintype.card (spanAt A u)) := by sorry

theorem minimizers (binary : ∀ x : G, x+x=0) [Fintype G] (A : G → C)
    {u : G} (ne : u ≠ 0) (f : G → Bool)
    (valid : Preserves A (flip u f)) (live : ∃ z, flip u f z ≠ z) :
    (moved (flip u f)).card = Fintype.card (spanAt A u) ↔
      ∃ a, f = onBlock (spanAt A u) a := by sorry

variable [Fintype G]

theorem quarter_switch (binary : ∀ x : G, x+x=0)
    (g : G → ℤ) (sign : ∀ x, g x = 1 ∨ g x = -1)
    {u : G} (ne : u ≠ 0) (H : AddSubgroup G)
    (radical : ∀ v ∈ H, ∃ k : ℤ, ∀ z, g (z+v) * g (z+v+u) = g z * g (z+u) * k)
    (index : Fintype.card G = 4 * Fintype.card H)
    (sum : 2 * corr g u = (Fintype.card G : ℤ)) (p : ℤ → C) (a : G) :
    let σ := flip u (onBlock H a)
    Preserves (p ∘ corr g) σ ∧ 4 * (moved σ).card = Fintype.card G ∧ ¬Affine σ := by sorry

def walk (A : G → ℤ) : ℕ → G → ℤ
  | 0 => fun x => if x = 0 then 1 else 0
  | r+1 => fun x => ∑ y, A y * walk A r (y+x)

def disc (A : G → ℤ) (r : ℕ) (u : G) : Finset G :=
  Finset.univ.filter fun v => walk A r (v+u) ≠ walk A r v
def tight (A : G → ℤ) (r t : ℕ) (u : G) := u ≠ 0 ∧ (disc A r u).card = t

theorem lower (binary : ∀ x : G, x+x=0) (A : G → ℤ) (r t : ℕ)
    (lower_bound : ∀ u, u ≠ 0 → t ≤ (disc A r u).card)
    (π : G → G) (auto : Preserves A π) (live : ∃ x, π x ≠ x) :
    t ≤ (moved π).card := by sorry

theorem classification (binary : ∀ x : G, x+x=0) (A : G → ℤ) (r t : ℕ) (ht : 0 < t)
    (lower_bound : ∀ u, u ≠ 0 → t ≤ (disc A r u).card)
    (sharp : ∀ u, tight A r t u → Fintype.card (spanAt A u) = t)
    (π : G → G) :
    Preserves A π ∧ (moved π).card = t ↔
    ∃ u a, tight A r t u ∧ π = flip u (onBlock (spanAt A u) a) := by sorry

theorem exact_test (binary : ∀ x : G, x+x=0) (A : G → ℤ) (r t : ℕ) (pos : 0 < t)
    (sep : ∀ u : G, u ≠ 0 → t ≤ (disc A r u).card) :
    (∀ u, tight A r t u → Fintype.card (spanAt A u) = t) ↔
    (∀ π : G → G, Preserves A π ∧ (moved π).card = t ↔
      ∃ u a, tight A r t u ∧ π = flip u (onBlock (spanAt A u) a)) := by sorry

end
end DiscreteTheory.Motion
