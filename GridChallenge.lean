module

public import GridSpec
import all Layers
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/- Statement comparison only. Never imported into an answer. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint
open Finset
open scoped Classical

abbrev F := ZMod 2

structure Sym where
  E : K ≃ₗ[F] K
  H : B ≃ₗ[F] B
  S : K →ₗ[F] B
  model_eq : ∀ z t, model (low (E z) + high (H t + S z)) = model (low z + high t)
  size_eq : ∀ s b, size s (b.comp H.symm.toLinearMap) = size s b
  keep : ∀ b, small b → small (b.comp H.symm.toLinearMap)
  unit : ∀ j : Fin 6, ∃ k : Fin 6,
    (LinearMap.proj j : Point).comp E.symm.toLinearMap = LinearMap.proj k

namespace Sym
variable (g : Sym) (a : Point)

def back (b : Tag) : Tag := b.comp g.H.symm.toLinearMap
def delta (b : Tag) : Point := a.comp g.E.toLinearMap + (g.back b).comp g.S
def move (b : Tag) (u : Point) : Point := u.comp g.E.toLinearMap + g.delta a b
noncomputable def act (P : Prefix) : Prefix := fun b => (P (g.back b)).image (g.move a b)

end Sym

def Reduced (rank : Prefix → ℕ) (s : ℤ) : Prop :=
  ∀ P, Candidate s P → (∀ (g : Sym) (a : Point), a ∈ P 0 → rank P ≤ rank (g.act a P)) →
    Refutes (pinned s P)

theorem noColumns_of_reduced (rank : Prefix → ℕ) (a : Reduced rank (-1))
    (b : Reduced rank 1) : NoColumns := by sorry

namespace Grid

theorem atlas_length : atlas.length = 136 := by sorry

theorem inLifts {s : ℤ} {P : Prefix} (c : Candidate s P) (hs : s = 1 ∨ s = -1)
    (i : Block) :
    ∃ T ∈ atlas, (P (label i)).image (pack i) ∈ lifts (P 0) i T := by sorry

theorem match_tables {s : ℤ} {P : Prefix} (c : Candidate s P)
    (i j k : Block) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : J) :
    edge i k (joint P i - table i (P 0)) x =
      edge j k (joint P j - table j (P 0)) (flip x) := by sorry

theorem balance {s : ℤ} {P : Prefix} (c : Candidate s P)
    (b : Tag) (hb : small b) (a : J) (ha : a = 1 ∨ a = 2) : coeff P (diag a) b = 0 := by sorry

theorem xor_eq {s : ℤ} {P : Prefix} (c : Candidate s P) (hs : s = 1 ∨ s = -1)
    (i : Block) (j : Fin 6) :
    parity (P (label i)) j % 2 = parity (P 0) j % 2 := by sorry

end Grid
end ThreeWeight.Unrestricted.Joint
