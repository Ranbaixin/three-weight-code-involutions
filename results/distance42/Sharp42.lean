module
public import AutoSupport
public import PlaneSpectrum
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Realize every allowable weight distribution in length 42 and
deduce the dimension maximum, without a support assumption. -/
@[expose] public section
namespace FlatGap
open FlatMoments Finset
open scoped Classical
noncomputable section

private theorem exists_from_plane (t : ℕ) (ht : t ≤ 5 ∨ t = 7) :
    ∃ i : Fin 42 → ((Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28) ∧
      count i 28 = t := by
  obtain ⟨c, _, hw, p, hp, z, hz, sz⟩ := (FlatPlane.spectrum t).mpr ht
  let k := FlatPlane.reduced (p ∘ c) z hz
  have w (x : FlatPlane.Msg) (hx : x ≠ 0) :
      weight k x = 20 ∨ weight k x = 24 ∨ weight k x = 28 := by
    unfold k
    rw [FlatPlane.projected_weight]
    exact FlatPlane.pullback z c hw p hp x hx
  let dualType (A : Type) [AddCommGroup A] [Module (ZMod 2) A] [Fintype A] :
      Fintype (Module.Dual (ZMod 2) A) :=
    Fintype.ofInjective (fun f : Module.Dual (ZMod 2) A => (f : A → ZMod 2))
      DFunLike.coe_injective
  obtain ⟨_, counted, _⟩ :=
    doubles k FlatPlane.msgCard (FlatPlane.nonzero _ _ hz) w
  have nt : count k 28 = t := by
    rw [← sz, FlatPlane.count_doubles _ z hz, counted]
  let e : FlatPlane.Q ≃ₗ[ZMod 2] FlatPlane.Msg :=
    LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq.symm
  refine ⟨fun j => (k j).comp e.toLinearMap, fun v hv =>
    w (e v) (fun h => hv (e.injective (h.trans (map_zero e).symm))), ?_⟩
  rw [← nt]
  unfold count
  rw [card_filter,card_filter]
  exact Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)

theorem weight_spectrum (t : ℕ) :
    (∃ i : Fin 42 → ((Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28) ∧
      count i 28 = t) ↔ t ≤ 5 ∨ t = 7 := by
  refine ⟨?_, exists_from_plane t⟩
  rintro ⟨i, hw, rfl⟩
  have size : Fintype.card (Fin 6 → ZMod 2) = 64 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rfl
  let : Fintype (Module.Dual (ZMod 2) (Fin 6 → ZMod 2)) :=
    Fintype.ofInjective (fun f => (f : (Fin 6 → ZMod 2) → ZMod 2)) DFunLike.coe_injective
  exact (doubles i size (auto_support i size hw) hw).2.2

theorem maximum_dimension_six :
    IsGreatest {k : ℕ | ∃ i : Fin 42 → ((Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28} 6 := by
  constructor
  · obtain ⟨i, hi, _⟩ := (weight_spectrum 7).mpr (.inr rfl)
    exact ⟨i, hi⟩
  · rintro k ⟨i, hi⟩
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using finrank_le_six i hi

end
end FlatGap
