module
public import Certificate
import all Layers
import Mathlib.Tactic.FinCases

/- Frozen comparison statements. This file is never imported by the proof. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint
open Finset
open scoped Classical

abbrev K := Fin 6 → ZMod 2
abbrev Four := Fin 4 → ZMod 2
abbrev Row := Tag → ℤ
abbrev Domain := K → Row → Prop

def low : K →ₗ[ZMod 2] V where
  toFun z := ![z 0,z 1,z 2,z 3,z 4,z 5,0,0,0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' c x := by funext i; fin_cases i <;> simp

structure Face where
  b : Tag
  o : K
  d : Four →ₗ[ZMod 2] K

noncomputable def rows (A : Generator) (l : Tag) (x : K) (b : Tag) : ℤ :=
  layer A high (l + b) (low x)

noncomputable def atRow (f : Face) (z : K) (r : Row) : ℤ :=
  ∑ t : Four, if f.o + f.d t = z then r f.b else 0

noncomputable def charge (fs : List Face) (z : K) (r : Row) : ℤ :=
  (fs.map (fun f => atRow f z r)).sum

inductive Refutes : Domain → Prop where
  | leaf {D : Domain} (fs : List Face) (c : K → ℤ)
      (localTest : ∀ z r, D z r → 16 ∣ charge fs z r - c z)
      (bad : ¬ 16 ∣ ∑ z, c z) : Refutes D
  | split {D left right : Domain} (z : K) (p : Row → Prop)
      (hl : ∀ x r, D x r → (x = z → p r) → left x r)
      (hr : ∀ x r, D x r → (x = z → ¬ p r) → right x r)
      (a : Refutes left) (b : Refutes right) : Refutes D

theorem Refutes.sound {D : Domain} (cert : Refutes D) (A : Generator) (l : Tag) :
    (∀ z, D z (rows A l z)) → False := by sorry

def admissible (s : ℤ) (z : K) (r : Row) : Prop :=
  if z = 0 then
    ∀ b, r b = 6 - bitSign (b e₁) - bitSign (b e₂) - bitSign (b e₃) +
      s * bitSign (b (e₁+e₂+e₃))
  else
    ∃ a : B → ℤ, (∀ t, if model (low z + high t) = 1 then a t = 0
      else a t = 1 ∨ a t = -1) ∧ ∀ b, r b = ∑ t, a t * bitSign (b t)

abbrev Point := K →ₗ[ZMod 2] ZMod 2
abbrev Prefix := Tag → Finset Point

def small (b : Tag) : Prop :=
  b = 0 ∨ b = LinearMap.proj 0 ∨ b = LinearMap.proj 1 ∨ b = LinearMap.proj 2

def size (s : ℤ) (b : Tag) : ℤ :=
  6 - bitSign (b e₁) - bitSign (b e₂) - bitSign (b e₃) +
    s * bitSign (b (e₁+e₂+e₃))

def coeff (P : Prefix) (z : K) (b : Tag) := ∑ v ∈ P b, bitSign (v z)

def pinned (s : ℤ) (P : Prefix) (z : K) (r : Row) : Prop :=
  admissible s z r ∧ ∀ b, small b → r b = coeff P z b

structure Candidate (s : ℤ) (P : Prefix) : Prop where
  origin : 0 ∈ P 0
  number : ∀ b, small b → ((P b).card : ℤ) = size s b
  units : ∀ b, small b → ∀ u ∈ P b, ∀ v ∈ P b, ∀ j : Fin 6, u + v ≠ LinearMap.proj j
  pass : ∀ z, ∃ r, pinned s P z r

/-- This is a finite obligation. Only the entries at tags 0,1,2,4 matter. -/
def PrefixCheck (s : ℤ) := ∀ P : Prefix, Candidate s P → Refutes (pinned s P)

theorem noColumns_of_prefix (a : PrefixCheck (-1)) (b : PrefixCheck 1) : NoColumns := by sorry

end ThreeWeight.Unrestricted.Joint

namespace ThreeWeight.Six
open Finset
open scoped Classical

abbrev F := ZMod 2
abbrev W := Fin 6 → F
def e (i : Fin 6) : W := fun j => if i = j then 1 else 0
def ones : W := fun _ => 1
def wt (x : W) : ℕ := ∑ i, (x i).val

variable {V : Type} [AddCommMonoid V] [Module F V]

def label (q : V → ℕ) (u v : V) : F :=
  if q (u+v) = (q u + q v) % 4 then 0 else 1

def columns (L : V →ₗ[F] W) : Set (V → F) :=
  {z | ∃ i, z = fun x => L x i}

/-- A candidate uses only q, the direction giving the constant bit and a pivot. -/
def decode (q : V → ℕ) (t u : V) : Set (V → F) :=
  {z | z = label q u ∨ ∃ v, q v = 1 ∧ q (u+v) = 2 ∧
    label q v ≠ label q (u+t) ∧ z = label q v}

def full (q : V → ℕ) : Prop :=
  ∃ f : W → V, Function.Injective (fun x => label q (f x))


theorem reconstruct_cover (q : V → ℕ) (L : V →ₗ[F] W) (t u : V)
    (hq : ∀ v, q v = wt (L v) % 4) (ht : L t = ones) (hr : full q) (hu : q u = 1) :
    decode q t u = columns L ∨ decode q t (u+t) = columns L := by sorry

end ThreeWeight.Six
