module
public import SixForms
public import Certificate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The six signed templates and the orientation of the affine witnesses. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Eight

abbrev Chart := Plane × B × B × B

noncomputable def entry (n : Template) (z : Chart) : ℤ :=
  let f := ref z.1.1 z.1.2
  let g := middle n z.1
  let h := lastSlice n z.1
  if z.2.1 = 0 then
    if z.2.2.1 = 0 then f*g*h*bitSign z.2.2.2 else g
  else if z.2.2.1=0 then f else h

def topFour (n : Fin 8) : Prop := n=0 ∨ n=1 ∨ n=4 ∨ n=5

def identified (n : Template) : Prop :=
  ∃ (i : Fin 8) (E : Chart ≃ₗ[B] V) (b : V), topFour i ∧
    ∀ z, entry n z=representative i (E z+b)

theorem identify (n : Template) (i : Fin 8) (b : V) (hi : topFour i)
    (f : Chart → V) (a : ∀ x y, f (x+y)=f x+f y)
    (inj : ∀ x, number (f x)=0 → x=0)
    (val : ∀ x, entry n x=representative i (f x+b)) : identified n := by
  have z : f 0=0 := by
    have e := a 0 0
    rw [add_zero,twice] at e
    exact e
  let L : Chart →ₗ[B] V := {
    toFun := f
    map_add' := a
    map_smul' := by intro r x; rcases bits r with rfl|rfl <;> simp [z] }
  have hl : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    apply inj
    change f x=0 at hx
    rw [hx]; rfl
  have eq : Fintype.card Chart = Fintype.card V := by
    rw [card]
    simp [Chart,Plane,Tri,B,Fintype.card_prod,ZMod.card]
  exact ⟨i,LinearEquiv.ofBijective L ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hl,eq⟩),b,hi,val⟩

theorem from_chart {g : V → ℤ} {n : Template} (h : identified n)
    (L : Chart ≃ₗ[B] V) (a : V) (eq : ∀ z, g (L z+a)=entry n z) :
    ∃ (i : Fin 8) (e : Unrestricted.Change) (w : V), topFour i ∧
      ∀ x, g (e (x+w))=representative i x := by
  obtain ⟨i,E,b,h4,r⟩ := h
  let e := E.symm.trans L
  refine ⟨i,e,b+e.symm a,h4,fun x => ?_⟩
  rw [← add_assoc,map_add,e.apply_symm_apply]
  change g (L (E.symm (x+b))+a) = _
  rw [eq,r,E.apply_symm_apply,add_assoc,twice,add_zero]

end ThreeWeight.Unrestricted.Four
