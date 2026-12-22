module
public import TwistFrame
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
namespace SliceStatement.Bias
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G]

def diff (g : G → ℤ) (u x : G) := g x * g (x+u)
def IsSign (g : G → ℤ) := ∀ x, g x = 1 ∨ g x = -1

/-- Every derivative is a character times a constant. -/
def IsQuad (g : G → ℤ) : Prop :=
  ∀ u, ∃ χ : G → ℤ, IsSign χ ∧ (∀ x y, χ (x+y) = χ x * χ y) ∧
    ∀ x, diff g u x = diff g u 0 * χ x
variable [Fintype G]
def ac (g : G → ℤ) (u : G) : ℤ := ∑ x, diff g u x
end SliceStatement.Bias
namespace SliceStatement.Unrestricted
open Finset Bias
open scoped Classical
abbrev V := Fin 9 → ZMod 2
abbrev Frequency := V →ₗ[ZMod 2] ZMod 2
theorem double (v : V) : v + v = 0 := by
  funext i
  exact (by decide : ∀ b : ZMod 2, b+b=0) (v i)

/-- The directions with constant multiplicative derivative of a sign. -/
def rad (g : V → ℤ) : AddSubgroup V where
  carrier := {u | ∃ k : ℤ, ∀ x, g (x+u) = g x * k}
  zero_mem' := ⟨1,fun x => by simp⟩
  add_mem' := by
    rintro u v ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,fun x => by rw [← add_assoc,hb,ha,mul_assoc]⟩
  neg_mem' := by
    intro u h
    rwa [show -u = u from neg_eq_of_add_eq_zero_right (double u)]
def Marked (g : V → ℤ) (u : V) (n : ℕ) : Prop :=
  u ≠ 0 ∧ ac g u = (if n = 32 then 128 else 256) ∧
    Fintype.card (rad (diff g u)) = n
variable {G : Type} [AddCommGroup G] [Fintype G]

structure SmallCubic (f : G → ℤ) : Prop where
  size : Fintype.card G = 64
  dbl : ∀ v : G, v+v = 0
  pm : IsSign f
  quad : ∀ v, IsQuad (diff f v)
  total : ∑ x, f x = -36
namespace SmallCubic
def Shape (f : G → ℤ) : Prop :=
  ∃ U W : AddSubgroup G, Fintype.card U = 8 ∧ Fintype.card W = 8 ∧
    Function.Bijective (fun t : U × W => t.1.val + t.2.val) ∧
    ∃ a : U, ∃ b : W, ∀ u : U, ∀ w : W,
      f (u.val + w.val) = if u = a then (if w = b then -1 else 1)
        else (if w = b then 1 else -1)
end SmallCubic
end SliceStatement.Unrestricted
namespace SliceStatement.Unrestricted.Twist
open Finset Bias
open scoped Classical

abbrev Bit := ZMod 2
abbrev Cube (n : ℕ) := Fin n → Bit
abbrev Six := Cube 6

def Plane (g : V → ℤ) (u : V) (a b : Frequency) : Prop :=
  (∀ c d : ZMod 2, ∃ x, a x = c ∧ b x = d) ∧
  a u = 0 ∧ b u = 0 ∧
  (∀ x, diff g u x = -1 ↔ a x = 0 ∧ b x = 0)

def flat (a b l : Frequency) := a.ker ⊓ b.ker ⊓ l.ker

def cut (g : V → ℤ) (e : Six →ₗ[ZMod 2] V) (x : V) (i : Six) := g (x + e i)

def profile (i j k : ℤ) : Prop :=
  (i = -36 ∧ j = -36 ∧ k = -20) ∨ (i = -36 ∧ j = -20 ∧ k = -36) ∨
  (i = -20 ∧ j = -36 ∧ k = -36) ∨ (i = -36 ∧ j = -28 ∧ k = -28) ∨
  (i = -28 ∧ j = -36 ∧ k = -28) ∨ (i = -28 ∧ j = -28 ∧ k = -36)

def weightSum (g : V → ℤ) (L : Six →ₗ[ZMod 2] V) (x : V) := ∑ i, cut g L x i

theorem six_split (g : V → ℤ) (s : IsSign g) (q : ∀ v, IsQuad (diff g v))
    (total : ∑ i, g i = -184) :
    ∃ (L : Six →ₗ[ZMod 2] V) (x : V), Function.Injective L ∧
      SmallCubic (cut g L x) ∧ SmallCubic.Shape (cut g L x) := by
  obtain ⟨L,x,h,b,c⟩ := ThreeWeight.Unrestricted.Twist.six_split g s q total
  exact ⟨L,x,h,⟨b.size,b.dbl,b.pm,b.quad,b.total⟩,c⟩

theorem profiles_at {g : V → ℤ} (s : IsSign g) (q : ∀ v, IsQuad (diff g v))
    (total : ∑ i, g i = -184) {u : V} (m : Marked g u 128) :
    ∃ (w x y z : V) (a b l : Frequency) (e : Six ≃ₗ[ZMod 2] ↥(flat a b l)),
      let f := fun v => g (w+v)
      let L := (flat a b l).subtype.comp e.toLinearMap
      Plane f u a b ∧ l u = 1 ∧ (a x=1 ∧ b x=0) ∧ (a y=0 ∧ b y=1) ∧
      (a z=1 ∧ b z=1) ∧ profile (weightSum f L x) (weightSum f L y) (weightSum f L z) := by
  exact ThreeWeight.Unrestricted.Twist.profiles_at s q total m

theorem triples {f g h : Six → ℤ} (sf : IsSign f) (sg : IsSign g) (sh : IsSign h)
    (cf : ∀ u, IsQuad (diff f u)) (cg : ∀ u, IsQuad (diff g u)) (ch : ∀ u, IsQuad (diff h u))
    (fg : IsQuad (fun x => f x*g x)) (fh : IsQuad (fun x => f x*h x))
    (ord : (∑ x, f x) ≤ ∑ x, g x) (ord' : (∑ x, g x) ≤ ∑ x, h x)
    (total : (∑ x, f x) + (∑ x, g x) + (∑ x, h x) = -92) :
    (∑ x, f x) = -36 ∧ (((∑ x, g x) = -36 ∧ (∑ x, h x) = -20) ∨
      ((∑ x, g x) = -28 ∧ (∑ x, h x) = -28)) := by
  exact ThreeWeight.Unrestricted.Twist.triples sf sg sh cf cg ch fg fh ord ord' total

theorem bias {f q : Six → ℤ}
    (s : IsSign f) (h : ∀ u, IsQuad (diff f u)) (t : IsSign q) (k : IsQuad q) :
    (8 : ℤ) ∣ (∑ x, f x * q x) - ∑ x, f x := by
  exact ThreeWeight.Unrestricted.Twist.bias s h t k

end SliceStatement.Unrestricted.Twist
