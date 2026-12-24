module
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Parity

@[expose] public section
namespace PointGap
open Finset
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
local notation "D" => V →ₗ[ZMod 2] ZMod 2

def part (B : Finset V) (f : D) := B.filter fun x => f x = 1

def Balanced (B : Finset V) : Prop := ∀ f : D, Even (part B f).card

def Orthogonal (B : Finset V) : Prop :=
  ∀ f g : D, Even (B.filter (fun x => f x = 1 ∧ g x = 1)).card

theorem bit (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h x

theorem support_sub (B : Finset V) (f : D) : part B f ⊆ B := filter_subset ..

theorem Orthogonal.part_bal {B : Finset V} (h : Orthogonal B) (f : D) :
    Balanced (part B f) := by
  intro g
  simpa only [part,filter_filter] using h f g

theorem Orthogonal.bal {B : Finset V} (h : Orthogonal B) : Balanced B := by
  intro f
  simpa only [part,and_self] using h f f

theorem Balanced.diff {B C : Finset V} (b : Balanced B) (c : Balanced C)
    (sub : C ⊆ B) : Balanced (B \ C) := by
  intro f
  have e : part (B \ C) f = part B f \ part C f := by
    ext x
    simp only [part,mem_filter,mem_sdiff]
    tauto
  have ss : part C f ⊆ part B f := filter_subset_filter _ sub
  rw [e,card_sdiff_of_subset ss]
  obtain ⟨i,hi⟩ := b f
  obtain ⟨j,hj⟩ := c f
  exact ⟨i-j, by omega⟩

theorem Balanced.small {S : Finset V} (h : Balanced S) (nz : ∀ x ∈ S, x ≠ (0:V))
    (non : S.Nonempty) : 3 ≤ S.card := by
  obtain ⟨x,hx⟩ := non
  by_contra! lt
  have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with eq|eq
  · obtain ⟨y,rfl⟩ := card_eq_one.mp eq
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (nz y (mem_singleton_self y))
    have bad := h f
    rw [show part {y} f = {y} by ext z; simp [part]; grind, card_singleton] at bad
    exact (by decide : ¬Even (1:ℕ)) bad
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp eq
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) (sub_ne_zero.mpr ne)
  rw [map_sub] at hf
  rcases bit (f a) with ha|ha <;> rcases bit (f b) with hb|hb <;>
    simp [ha,hb] at hf
  · have bad := h f
    rw [show part {a,b} f = {b} by ext z; simp [part]; grind, card_singleton] at bad
    exact (by decide : ¬Even (1:ℕ)) bad
  · have bad := h f
    rw [show part {a,b} f = {a} by ext z; simp [part]; grind, card_singleton] at bad
    exact (by decide : ¬Even (1:ℕ)) bad

theorem Balanced.drop {S : Finset V} (h : Balanced S) (a : V) (g : D)
    (zero : ∀ y ∈ S.erase a, g y = 0) : ∀ y ∈ S, g y = 0 := by
  have sub : part S g ⊆ {a} := by
    intro y hy
    obtain ⟨yS,one⟩ := mem_filter.mp hy
    apply mem_singleton.mpr
    by_contra ne
    exact zero_ne_one ((zero y (mem_erase.mpr ⟨ne,yS⟩)).symm.trans one)
  have le := card_le_card sub
  rw [card_singleton] at le
  obtain ⟨m,hm⟩ := h g
  intro y hy
  refine (bit (g y)).resolve_right fun one => ?_
  have := card_pos.mpr (show (part S g).Nonempty from ⟨y, mem_filter.mpr ⟨hy,one⟩⟩)
  omega

theorem small_spanning [Fintype V] (S C : Finset V) (hc : C.card ≤ 3)
    (span : ∀ f : D, (∀ x ∈ C, f x = 0) → ∀ x ∈ S, f x = 0) : S.card ≤ 8 := by
  let W := Submodule.span (ZMod 2) (↑C : Set V)
  have incl (x) (hx : x ∈ S) : x ∈ W := by
    by_contra nx
    obtain ⟨f,ne,bot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem nx inferInstance
    apply ne
    refine span f (fun y hy => ?_) x hx
    have hyW : y ∈ W := Submodule.subset_span (show y ∈ (↑C : Set V) from hy)
    have yy : f y ∈ W.map f := Submodule.mem_map_of_mem hyW
    rwa [bot, Submodule.mem_bot] at yy
  let u : S → W := fun x => ⟨x, incl _ x.property⟩
  have inj : Function.Injective u := fun _ _ e => Subtype.ext (congrArg (fun z : W => z.val) e)
  have le : Module.finrank (ZMod 2) W ≤ C.card := by
    simpa [W] using finrank_span_le_card (R := ZMod 2) (↑C : Set V)
  have bd := Fintype.card_le_of_injective u inj
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at bd
  exact bd.trans (Nat.pow_le_pow_right (by decide) (le.trans hc))

end PointGap
