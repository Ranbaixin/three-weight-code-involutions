module

public import PrefixRows
import all Moments
import all Layers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Symmetries act on an assignment even after the high labels were
normalized and a translated column became zero. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint
open Finset
open scoped Classical
abbrev F := ZMod 2

def first : V →ₗ[F] K where
  toFun x := ![x 0,x 1,x 2,x 3,x 4,x 5]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' c x := by funext i; fin_cases i <;> simp

def last : V →ₗ[F] B where
  toFun x := ![x 6,x 7,x 8]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' c x := by funext i; fin_cases i <;> simp

private theorem fst_low (z : K) : first (low z) = z := by
  funext i; fin_cases i <;> rfl
private theorem snd_low (z : K) : last (low z) = 0 := by
  funext i; fin_cases i <;> rfl
private theorem fst_high (t : B) : first (high t) = 0 := by
  funext i; fin_cases i <;> rfl
private theorem snd_high (t : B) : last (high t) = t := by
  funext i; fin_cases i <;> rfl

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

def lift (D : Generator) : Generator where
  toFun x i := D (low (g.E (first x)) + high (g.H (last x) + g.S (first x))) i +
    a (g.E (first x))
  map_add' x y := by
    funext i
    simp only [map_add,Pi.add_apply]
    ac_rfl
  map_smul' c x := by
    funext i
    simp only [map_smul, ← smul_add,Pi.smul_apply,RingHom.id_apply]

private theorem tags (D : Generator) (b : Tag) (i : Position) :
    tagged (g.lift a D) high b i ↔ tagged D high (g.back b) i := by
  have high_eq (t : B) : g.lift a D (high t) i = D (high (g.H t)) i := by
    simp [lift,fst_high,snd_high]
  unfold tagged
  simp_rw [high_eq]
  constructor
  · intro h t
    simpa [back] using h (g.H.symm t)
  · intro h t
    simpa [back] using h (g.H t)

theorem row_move (D : Generator) (z : K) (b : Tag) :
    rows (g.lift a D) 0 z b = rows D 0 (g.E z) (g.back b) * bitSign (g.delta a b z) := by
  unfold rows layer
  rw [zero_add,zero_add,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [tags]
  split
  · rename_i hit
    have val : g.lift a D (low z) i = D (low (g.E z)) i + g.delta a b z := by
      simp only [lift,LinearMap.coe_mk,AddHom.coe_mk,fst_low,snd_low,map_zero,
        map_add,Pi.add_apply,delta,LinearMap.add_apply,LinearMap.comp_apply,LinearEquiv.coe_coe]
      rw [hit]
      rw [add_assoc, add_assoc, add_comm (g.back b (g.S z))]
      simp
    rw [val]
    exact sign_add _ _
  · rw [zero_mul]

theorem coeff_move (P : Prefix) (z : K) (b : Tag) :
    coeff (g.act a P) z b = coeff P (g.E z) (g.back b) * bitSign (g.delta a b z) := by
  have inj : Function.Injective (g.move a b) := by
    intro u v e
    have t : u.comp g.E.toLinearMap = v.comp g.E.toLinearMap := add_right_cancel e
    apply LinearMap.ext
    intro x
    simpa using DFunLike.congr_fun t (g.E.symm x)
  rw [coeff,act,sum_image inj.injOn,coeff,sum_mul]
  apply sum_congr rfl
  intro u _
  exact sign_add _ _

theorem transport {D : Generator} {s : ℤ} {P : Prefix}
    (p : ∀ z, pinned s P z (rows D 0 z)) (z : K) :
    pinned s (g.act a P) z (rows (g.lift a D) 0 z) := by
  obtain ⟨adm,spec⟩ := p (g.E z)
  refine ⟨?_,?_⟩
  · by_cases zero : z = 0
    · subst z
      rw [map_zero,admissible,ite_eq_left rfl] at adm
      rw [admissible,ite_eq_left rfl]
      intro b
      rw [row_move,map_zero,map_zero,show bitSign 0 = 1 by rfl,mul_one,adm]
      exact g.size_eq s b
    have ne : g.E z ≠ 0 := (map_ne_zero_iff g.E g.E.injective).mpr zero
    rw [admissible,ite_eq_right ne] at adm
    rw [admissible,ite_eq_right zero]
    obtain ⟨c,hc,hv⟩ := adm
    let e := g.H.toEquiv.trans (Equiv.addRight (g.S z))
    refine ⟨fun t => c (e t) * bitSign (a (g.E z)),?_,?_⟩
    · intro t
      have v := hc (e t)
      have fix : model (low (g.E z) + high (e t)) = model (low z + high t) :=
        g.model_eq z t
      rw [fix] at v
      by_cases f : model (low z + high t) = 1 <;> simp only [f, ↓reduceIte] at v ⊢
      · simp [v]
      · rcases v with h|h <;> rw [h,bitSign] <;> split <;> decide
    · intro b
      rw [row_move,hv,← Equiv.sum_comp e (fun t => c t * bitSign (g.back b t)),sum_mul]
      apply sum_congr rfl
      intro t _
      have ev : g.back b (e t) + g.delta a b z = a (g.E z) + b t := by
        change g.back b (g.H t + g.S z) + (a (g.E z) + g.back b (g.S z)) = _
        have one : g.back b (g.H t) = b t := by simp [back]
        rw [map_add,one,add_add_add_comm,show g.back b (g.S z) + g.back b (g.S z) = 0
          from (by decide : ∀ x : F, x + x = 0) _,add_zero,add_comm]
      have eq : bitSign (g.back b (e t)) * bitSign (g.delta a b z) =
          bitSign (a (g.E z)) * bitSign (b t) := by
        change sign _ * sign _ = sign _ * sign _
        rw [← sign_add,← sign_add,ev]
      rw [mul_assoc,eq,← mul_assoc]
  · intro b sm
    rw [row_move,spec (g.back b) (g.keep _ sm),coeff_move]

theorem preserve {D : Generator} {s : ℤ} {P : Prefix} (cand : Candidate s P)
    (p : ∀ z, pinned s P z (rows D 0 z)) (ha : a ∈ P 0) : Candidate s (g.act a P) := by
  have passed := g.transport a p
  refine ⟨?_,?_,?_,fun z => ⟨_,passed z⟩⟩
  · have zb : g.back 0 = 0 := by ext; simp [back]
    rw [act,zb]
    apply mem_image.mpr
    refine ⟨a,ha,?_⟩
    ext x
    simp only [move,delta,LinearMap.add_apply,LinearMap.comp_apply,zb,LinearMap.zero_apply,
      add_zero]
    exact (by decide : ∀ u : F, u+u=0) _
  · intro b h
    obtain ⟨m,w⟩ := passed 0
    rw [admissible,ite_eq_left rfl] at m
    have t := w b h
    rw [m] at t
    simpa [size,coeff,bitSign] using t.symm
  · intro b h u hu v hv j eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨k,hk⟩ := g.unit j
    apply cand.units _ (g.keep b h) _ hx _ hy k
    rw [← hk,← eq]
    apply LinearMap.ext
    intro z
    simp only [LinearMap.add_apply,LinearMap.comp_apply,move,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    rw [add_add_add_comm,show g.delta a b (g.E.symm z) + g.delta a b (g.E.symm z) = 0
      from (by decide : ∀ x : F, x + x = 0) _,add_zero]

end Sym

def Reduced (rank : Prefix → ℕ) (s : ℤ) : Prop :=
  ∀ P, Candidate s P → (∀ (g : Sym) (a : Point), a ∈ P 0 → rank P ≤ rank (g.act a P)) →
    Refutes (pinned s P)

theorem noColumns_of_reduced (rank : Prefix → ℕ) (a : Reduced rank (-1))
    (b : Reduced rank 1) : NoColumns := by
  rintro ⟨A,h⟩
  obtain ⟨s,P,D,hs,c,m⟩ := get_prefix h
  let goal (n : ℕ) := ∃ (Q : Prefix) (U : Generator), rank Q = n ∧ Candidate s Q ∧
    ∀ z, pinned s Q z (rows U 0 z)
  have ex : ∃ n, goal n := ⟨_,P,D,rfl,c,m⟩
  obtain ⟨Q,U,e,d,w⟩ := Nat.find_spec ex
  have minimal (g : Sym) (u : Point) (hu : u ∈ Q 0) : rank Q ≤ rank (g.act u Q) := by
    rw [e]
    exact Nat.find_min' ex ⟨_,_,rfl,g.preserve u d w hu,g.transport u w⟩
  rcases hs with rfl|rfl
  · exact (b Q d minimal).sound U 0 w
  · exact (a Q d minimal).sound U 0 w

end ThreeWeight.Unrestricted.Joint
