module

public import Fold32Recognition
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-! At length five the unnormalised energy may agree in different
dimensions, even for codes of full support. -/
@[expose] public section
namespace ThreeWeight.General.Fold32
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

private abbrev B := ZMod 2
private abbrev W := Fin 5 → B

private def one : B →ₗ[B] W where
  toFun x _ := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def two : (B × B) →ₗ[B] W where
  toFun p := ![p.1,p.1,p.2,p.2,p.1+p.2]
  map_add' x y := by
    funext i
    fin_cases i <;> simp
    ac_rfl
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [smul_eq_mul,mul_add]

private def contribution (w : W) : ℤ :=
  (5 - 2 * (wt w : ℤ) - (if wt w % 2 = 0 then 1 else -1)) ^ 2

private theorem sum_range {M : Type} [AddCommGroup M] [Module B M] [Fintype M]
    (f : M →ₗ[B] W) (h : Function.Injective f) :
    energy f.range = ∑ x : M, contribution (f x) := by
  let : Fintype f.range := Fintype.ofFinite f.range
  exact (Fintype.sum_equiv (LinearEquiv.ofInjective f h).toEquiv _
    (fun w : f.range => contribution w.val) (fun _ => rfl)).symm

theorem odd_full_support_example :
    ∃ C D : Space 5,
      (∀ i : Fin 5, ∃ x : C, x.val i ≠ 0) ∧
      (∀ i : Fin 5, ∃ x : D, x.val i ≠ 0) ∧
      Module.finrank (ZMod 2) C = 1 ∧ Module.finrank (ZMod 2) D = 2 ∧
      energy C = 32 ∧ energy D = 32 := by
  have i1 : Function.Injective one := fun _ _ e => congrFun e 0
  have i2 : Function.Injective two :=
    fun _ _ e => Prod.ext (congrFun e 0) (congrFun e 2)
  refine ⟨one.range,two.range,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact ⟨⟨_,1,rfl⟩,one_ne_zero⟩
  · have full : ∀ i : Fin 5, ∃ a b : ZMod 2, two (a,b) i ≠ 0 := by decide +kernel
    intro i
    obtain ⟨a,b,h⟩ := full i
    exact ⟨⟨_,(a,b),rfl⟩,h⟩
  · rw [LinearMap.finrank_range_of_inj i1,Module.finrank_self]
  · rw [LinearMap.finrank_range_of_inj i2,Module.finrank_prod,Module.finrank_self]
  · rw [sum_range one i1]
    decide +kernel
  · rw [sum_range two i2]
    decide +kernel

end
end ThreeWeight.General.Fold32
