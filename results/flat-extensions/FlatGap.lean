module
public import PointBound
public import FlatMoments
public import FlatOrth
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace FlatGap
open Finset FlatMoments
open scoped Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

def centre (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) : Finset V :=
  univ.filter (fun v => weight i v = 24)

variable (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
  (hv : Fintype.card V = 64) (hn : ∀ j, i j ≠ 0)
  (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28)

theorem nz : ∀ v ∈ centre i, v ≠ (0:V) := by
  intro v h e
  subst v
  simp [centre,weight] at h

include hv hw in
theorem orth : PointGap.Orthogonal (centre i) :=
  FlatOrth.even_filter hv i hw

include hv hn hw in
theorem upper :
    (count i 28 ≤ 5 ∨ count i 28 = 7) ∧
    ordered i = 2 * count i 28 ∧ count i 24 + 2 * count i 28 = 21 := by
  have h := moments i hv hn hw
  refine ⟨?_,h⟩
  change ordered i = 2 * count i 28 ∧ (centre i).card + 2 * count i 28 = 21 at h
  have odd : Odd (centre i).card := ⟨10 - count i 28,by omega⟩
  have gap := PointGap.odd_gap _ (nz i) (orth i hv hw) odd
  omega

include hv hn hw in
theorem doubles [Fintype (V →ₗ[ZMod 2] ZMod 2)] :
    (∀ a, multiplicity i a ≤ 2) ∧
    (univ.filter fun a => multiplicity i a = 2).card = count i 28 ∧
    (count i 28 ≤ 5 ∨ count i 28 = 7) :=
  ⟨multiplicity_le_two i hv hn hw, double_count i hv hn hw, (upper i hv hn hw).1⟩

end
end FlatGap
