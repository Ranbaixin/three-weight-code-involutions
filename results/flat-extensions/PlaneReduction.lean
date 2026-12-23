module
public import PlaneDefs
public import FlatGap
import Mathlib.Tactic.FinCases

/-! Move the distinguished fibre to zero, restrict to the six dimensional
dual, and delete precisely the six coordinates that vanished. -/
@[expose] public section
namespace FlatPlane
open Finset FlatMoments
open scoped Classical
noncomputable section

abbrev F := ZMod 2
abbrev Msg := Module.Dual F Q

local instance dualType (A : Type) [AddCommGroup A] [Module F A] [Fintype A] :
    Fintype (Module.Dual F A) :=
  Fintype.ofInjective (fun f : Module.Dual F A => (f : A → F)) DFunLike.coe_injective

theorem dualCard (A : Type) [AddCommGroup A] [Module F A] [Fintype A] :
    Fintype.card (Module.Dual F A) = Fintype.card A := by
  rw [Module.card_eq_pow_finrank (K := F), Subspace.dual_finrank_eq,
    Module.card_eq_pow_finrank (K := F) (V := A)]

theorem msgCard : Fintype.card Msg = 64 := by
  rw [dualCard, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rfl

theorem eval_symm (x y : W) : eval8 x y = eval8 y x := by
  simp [eval8,mul_comm]

theorem every_form (f : Module.Dual F W) : ∃ x : W, eval8 x = f := by
  have inj : Function.Injective eval8 := by
    intro a b e
    funext j
    have h := DFunLike.congr_fun e (Pi.single j 1)
    fin_cases j <;> simpa [eval8, Pi.single_apply] using h
  have bij : Function.Bijective eval8 :=
    (Fintype.bijective_iff_injective_and_card eval8).mpr ⟨inj,(dualCard W).symm⟩
  exact bij.surjective f

def reindex (q : Fin 48 → Q) (y : Q) (hy : mass q y = 6) :
    Fin 42 ≃ {j // ¬q j = y} := by
  apply Equiv.symm
  apply Fintype.equivFinOfCardEq
  rw [Fintype.card_subtype_compl, Fintype.card_subtype, Fintype.card_fin]
  change 48 - mass q y = 42
  omega

variable (q : Fin 48 → Q) (y : Q) (hy : mass q y = 6)

theorem retain (test : Q → Prop) [DecidablePred test] (none : ¬test y) :
    (univ.filter fun j => test (q (reindex q y hy j).val)).card =
      (univ.filter fun j => test (q j)).card := by
  let e := reindex q y hy
  apply card_bij (fun i _ => (e i).val)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ eq => e.injective (Subtype.ext eq)
  · intro j hj
    have hj' := (mem_filter.mp hj).2
    have ne : q j ≠ y := by intro eq; exact none (eq ▸ hj')
    obtain ⟨i,hi⟩ := e.surjective ⟨j,ne⟩
    have eq : (e i).val = j := congrArg Subtype.val hi
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
    change test (q (e i).val)
    rwa [eq]

def label (y : Q) : Q ≃ Module.Dual F Msg :=
  (Equiv.subRight y).trans (Module.evalEquiv F Q).toEquiv

theorem origin : label y y = 0 := by
  change Module.evalEquiv F Q (y - y) = 0
  rw [sub_self, map_zero]

def reduced : Fin 42 → Module.Dual F Msg :=
  fun j => label y (q (reindex q y hy j).val)

theorem nonzero (j : Fin 42) : reduced q y hy j ≠ 0 := by
  rw [← origin y]
  exact fun e => (reindex q y hy j).property ((label y).injective e)

theorem relabel (z : Q) : multiplicity (reduced q y hy) (label y z) =
    if z = y then 0 else mass q z := by
  split
  next eq =>
    subst z
    rw [origin]
    exact multiplicity_zero _ (nonzero q y hy)
  next ne =>
    unfold FlatMoments.multiplicity reduced mass
    simp only [Equiv.apply_eq_iff_eq]
    exact retain q y hy (fun x => x = z) (Ne.symm ne)

theorem count_doubles :
    (univ.filter fun z => mass q z = 2).card =
    (univ.filter fun a => multiplicity (reduced q y hy) a = 2).card := by
  rw [card_filter,card_filter]
  refine Fintype.sum_equiv (label y) _ _ fun z => ?_
  rw [relabel]
  by_cases e : z = y
  · subst z; simp [hy]
  · simp [e]


theorem projected_weight (x : Msg) :
    weight (reduced q y hy) x = (univ.filter fun j => x (q j) ≠ x y).card := by
  have rr := retain q y hy (fun z => x z ≠ x y) (not_not.mpr rfl)
  rw [← rr]
  unfold weight
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  change x (q (reindex q y hy j).val - y) ≠ 0 ↔ _
  rw [map_sub, sub_ne_zero]

theorem pullback (c : Fin 48 → W)
    (hw : ∀ b : W, b ≠ 0 → FlatOrth.wt (fun j => eval8 (c j)) b = 20 ∨
      FlatOrth.wt (fun j => eval8 (c j)) b = 24 ∨ FlatOrth.wt (fun j => eval8 (c j)) b = 28)
    (p : W →ₗ[F] Q) (hp : Function.Surjective p)
    (x : Msg) (hx : x ≠ 0) :
    let w := (univ.filter fun j => x (p (c j)) ≠ x y).card
    w = 20 ∨ w = 24 ∨ w = 28 := by
  obtain ⟨b,e⟩ := every_form (x.comp p)
  have ne : b ≠ 0 := by
    intro z
    apply hx
    apply LinearMap.ext
    intro v
    obtain ⟨a,rfl⟩ := hp v
    change (x.comp p) a = 0
    rw [← e,eval_symm,z,map_zero]
  have ev (j) : eval8 (c j) b = x (p (c j)) := by rw [eval_symm,e]; rfl
  have sum := card_filter_add_card_filter_not (s := univ) (fun j => x (p (c j)) ≠ 0)
  simp only [not_not, card_univ, Fintype.card_fin] at sum
  have a := hw b ne
  simp only [FlatOrth.wt,ev] at a
  dsimp only
  rcases PointGap.bit (x y) with z|o
  · simpa only [z] using a
  · have ch (z : F) : z ≠ x y ↔ z = 0 := by
      rw [o]
      exact (by decide : ∀ t : ZMod 2, t ≠ 1 ↔ t = 0) z
    simp only [ch]
    omega

theorem gap (c : Fin 48 → W)
    (hw : ∀ b : W, b ≠ 0 → FlatOrth.wt (fun j => eval8 (c j)) b = 20 ∨
      FlatOrth.wt (fun j => eval8 (c j)) b = 24 ∨ FlatOrth.wt (fun j => eval8 (c j)) b = 28)
    (t : ℕ) (ht : HasPlane c t) : t ≤ 5 ∨ t = 7 := by
  obtain ⟨p,hp,z,hz,sz⟩ := ht
  have w (x : Msg) (hx : x ≠ 0) :
      weight (reduced (p ∘ c) z hz) x = 20 ∨ weight (reduced (p ∘ c) z hz) x = 24 ∨
      weight (reduced (p ∘ c) z hz) x = 28 := by
    rw [projected_weight]
    exact pullback z c hw p hp x hx
  obtain ⟨_,counted,upper⟩ :=
    FlatGap.doubles _ msgCard (nonzero _ _ hz) w
  rw [← sz,count_doubles _ z hz,counted]
  exact upper

end
end FlatPlane
