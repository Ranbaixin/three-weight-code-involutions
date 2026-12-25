module
public import LowDualDefs

/-! Multiplicities of sums of distinct coordinate positions.
Each unordered pair is represented in increasing order. -/
@[expose] public section
namespace ThreeWeight.General.LowDual
open Finset
open scoped Classical
noncomputable section

def PairFibre {n : ℕ} (C : Space n) (a : Form C) :=
  univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ coord C p.1 + coord C p.2 = a)

def DistinctSums {n : ℕ} (C : Space n) : Prop := ∀ a, (PairFibre C a).card ≤ 1

end
end ThreeWeight.General.LowDual
