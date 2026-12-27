module
public import SimplexSpin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Generating columns, contraction and the covering radius of a binary linear code. -/
@[expose] public section
namespace ThreeWeight.General.IntegralWalsh
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable {I : Type*} [Fintype I]

def full (g : I → V) : Prop :=
  ∀ v : Form V, (∀ i, v (g i) = 0) → v = 0

def legitimate (g : I → V) : Prop :=
  full g ∧ ∀ i, g i ≠ 0

def projective (g : I → V) : Prop := legitimate g ∧ Function.Injective g

def mult (g : I → V) (v : V) : ℕ := (univ.filter fun i => g i = v).card

def oddSet (g : I → V) : Finset V := univ.filter fun v => mult g v % 2 = 1

def contract (g : I → V) : (oddSet g) → V := Subtype.val

def distance (g : I → V) (y : I → ZMod 2) (a : Form V) : ℕ :=
  (univ.filter fun i => y i ≠ a (g i)).card

def reaches (g : I → V) (r : ℕ) (y : I → ZMod 2) : Prop :=
  ∀ a : Form V, r ≤ distance g y a

def radius (g : I → V) (r : ℕ) : Prop :=
  (∀ y, ∃ a : Form V, distance g y a ≤ r) ∧ ∃ y, reaches g r y

def normalized (g : I → V) (t : ℕ) : Prop :=
  radius g (t + (Fintype.card I - (oddSet g).card) / 2)

def opposite (g : I → V) (y : I → ZMod 2) : Prop :=
  ∃ a : Form V, ∀ i, y i ≠ a (g i)

def loadAt (g : I → V) (y : I → ZMod 2) (v : V) : ℤ :=
  ∑ i ∈ univ.filter (fun i => g i = v), -spin (y i)

def padded (g : I → V) (y : I → ZMod 2) (k : ℤ) (v : V) : ℤ :=
  loadAt g y v + if v = 0 then k else 0

omit [Fintype V] in
theorem count_sign (g : I → V) (y : I → ZMod 2) (a : Form V) :
    ∑ i, -spin (y i) * spin (a (g i)) =
    2 * (distance g y a : ℤ) - Fintype.card I := by
  have t : ∀ x z : ZMod 2, -spin x * spin z =
      2 * (if x ≠ z then 1 else 0) - 1 := by decide
  simp_rw [t]
  rw [sum_sub_distrib,←mul_sum,sum_boole]
  simp [distance]

theorem spectrum_distance (g : I → V) (y : I → ZMod 2) (k : ℤ) (a : Form V) :
    coeff (padded g y k) ⊤ a =
      2 * (distance g y a : ℤ) - Fintype.card I + k := by
  rw [plain,←count_sign]
  simp only [padded,loadAt,add_mul,sum_add_distrib,sum_mul,ite_mul,zero_mul]
  congr 1
  · rw [← Finset.sum_fiberwise univ g (fun i => -spin (y i) * spin (a (g i)))]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  · simp

omit [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] in
theorem load_vacant {g : I → V} {v : V} (missing : ∀ i, g i ≠ v)
    (y : I → ZMod 2) : loadAt g y v = 0 := by
  have q : univ.filter (fun i => g i = v) = ∅ := by
    ext i
    simp [missing i]
  rw [loadAt,q,sum_empty]

omit [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] in
theorem single_fiber {g : I → V} (inj : Function.Injective g) (i : I) :
    univ.filter (fun j => g j = g i) = {i} := by
  ext j
  simp [inj.eq_iff]

omit [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] in
theorem load_used {g : I → V} (inj : Function.Injective g)
    (y : I → ZMod 2) (i : I) : loadAt g y (g i) = -spin (y i) := by
  rw [loadAt,single_fiber inj i,sum_singleton]


end
end ThreeWeight.General.IntegralWalsh
