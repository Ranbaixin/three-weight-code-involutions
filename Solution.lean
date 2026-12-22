module

public import Involutions

namespace ThreeWeight
open Finset

/-- There are 210 ordered triples of coordinates which sum to zero on every word. -/
public theorem dual_triples_ordered (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hs : FullSupport C) (hw : AllowedWeights C) : ∑ k, pairCount C k = 210 :=
  ordered_triples C dim hs hw

/-- Every coordinate involution preserving the code fixes a position. -/
public theorem involution_fixes_coordinate (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hs : FullSupport C) (hw : AllowedWeights C) (p : Equiv.Perm Position)
    (hp : Preserves C p) (h₂ : ∀ i, p (p i) = i) : ∃ i, p i = i :=
  fixed_position C dim hs hw p hp h₂

/-- Uniform even cycles include the candidate cycle types 12⁴ and 8⁶. -/
public theorem uniform_even_cycles_excluded (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hs : FullSupport C) (hw : AllowedWeights C) (p : Equiv.Perm Position)
    (hp : Preserves C p) (m : ℕ) (positive : 0 < m) :
    ¬ ∀ i : Position, Function.minimalPeriod p i = 2 * m :=
  no_uniform_even_cycles C dim hs hw p hp m positive

end ThreeWeight
