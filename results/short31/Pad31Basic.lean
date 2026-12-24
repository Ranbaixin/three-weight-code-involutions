module
public import Four32
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Module.Submodule.Equiv

/-! Appending a fixed zero coordinate. The linear bijection and all
weight counts are independent of the dimension and of any allowed weights. -/
@[expose] public section
namespace ThreeWeight.General.Pad31
open Finset Sharp32
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def Allowed31 (C : Space 31) : Prop :=
  ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20

def Equivalent31 (C E : Space 31) : Prop :=
  ∃ p : Equiv.Perm (Fin 31), ∀ w : Fin 31 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ E

def countAt31 (C : Space 31) (t : ℕ) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt x.val = t).card

def zeros31 (C : Space 31) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun i : Fin 31 => ∀ x : C, x.val i = 0).card

def padWord : (Fin 31 → ZMod 2) →ₗ[ZMod 2] (Fin 32 → ZMod 2) where
  toFun w := Fin.snoc (α := fun _ => ZMod 2) w 0
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Pi.add_apply,Fin.snoc_last,add_zero]
    · simp
  map_smul' a x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Pi.smul_apply,Fin.snoc_last,smul_zero]
    · simp

@[simp] theorem pad_last (w : Fin 31 → ZMod 2) :
    padWord w (Fin.last 31) = 0 := by
  simp only [padWord,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_last]

@[simp] theorem pad_cast (w : Fin 31 → ZMod 2) (i : Fin 31) :
    padWord w i.castSucc = w i := by simp [padWord]

theorem pad_injective : Function.Injective padWord := by
  intro v w h
  funext i
  simpa only [pad_cast] using congrFun h i.castSucc

theorem pad_init (w : Fin 32 → ZMod 2) (hw : w (Fin.last 31) = 0) :
    padWord (fun i => w i.castSucc) = w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (pad_last _).trans hw.symm
  · exact pad_cast _ _

theorem weight_pad (w : Fin 31 → ZMod 2) : wt (padWord w) = wt w := by
  simp only [wt,card_filter]
  rw [Fin.sum_univ_castSucc,pad_last]
  simp

def pad (C : Space 31) : Space 32 := (padWord.comp C.subtype).range

def padEquiv (C : Space 31) : C ≃ₗ[ZMod 2] pad C :=
  LinearEquiv.ofInjective (padWord.comp C.subtype) (pad_injective.comp C.subtype_injective)

theorem padEquiv_val (C : Space 31) (x : C) :
    (padEquiv C x).val = padWord x.val := rfl

theorem mem_pad (C : Space 31) (w : Fin 32 → ZMod 2) :
    w ∈ pad C ↔ (fun i : Fin 31 => w i.castSucc) ∈ C ∧ w (Fin.last 31) = 0 := by
  change (∃ x : C, padWord x.val = w) ↔ _
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨?_,pad_last _⟩
    simpa only [pad_cast] using x.property
  · rintro ⟨h,hz⟩
    exact ⟨⟨_,h⟩,pad_init w hz⟩

theorem finrank_pad (C : Space 31) :
    Module.finrank (ZMod 2) (pad C) = Module.finrank (ZMod 2) C :=
  (padEquiv C).finrank_eq.symm

theorem allowed_pad (C : Space 31) : Allowed (pad C) ↔ Allowed31 C := by
  have e (x : C) : wt (padEquiv C x).val = wt x.val := weight_pad x.val
  constructor
  · intro h x hx
    have g := h (padEquiv C x) (fun t => hx ((padEquiv C).injective (t.trans (map_zero (padEquiv C)).symm)))
    rw [e] at g
    exact g
  · intro h y
    obtain ⟨x,rfl⟩ := (padEquiv C).surjective y
    intro hx
    rw [e]
    exact h x (fun t => hx (by rw [t,map_zero]))

theorem count_pad (C : Space 31) (t : ℕ) : countAt (pad C) t = countAt31 C t := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (pad C) := Fintype.ofFinite _
  have e := Equiv.sum_comp (padEquiv C).toEquiv
    (fun x : pad C => if wt x.val = t then (1 : ℕ) else 0)
  have h (x : C) : wt ((padEquiv C).toEquiv x).val = wt x.val := weight_pad x.val
  simp only [h,← card_filter] at e
  exact e.symm

theorem zero_last (C : Space 31) (y : pad C) : y.val (Fin.last 31) = 0 :=
  ((mem_pad C _).mp y.property).2

theorem zeros_pad (C : Space 31) : zeros (pad C) = zeros31 C + 1 := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (pad C) := Fintype.ofFinite _
  have e (i : Fin 31) :
      (∀ y : pad C, y.val i.castSucc = 0) ↔ ∀ x : C, x.val i = 0 := by
    constructor
    · intro h x
      exact (pad_cast x.val i).symm.trans (h (padEquiv C x))
    · intro h y
      obtain ⟨x,rfl⟩ := (padEquiv C).surjective y
      exact (pad_cast x.val i).trans (h x)
  unfold zeros zeros31
  rw [card_filter,Fin.sum_univ_castSucc]
  simp only [e,ite_eq_left (zero_last C),← card_filter]

theorem upper (C : Space 31) (hc : Allowed31 C) : Module.finrank (ZMod 2) C ≤ 10 := by
  rw [← finrank_pad C]
  exact Sharp32.optimal.1 _ ((allowed_pad C).mpr hc)

theorem zero_count (C : Space 31) (hc : Allowed31 C)
    (hk : Module.finrank (ZMod 2) C = 10) : zeros31 C = 0 ∧ zeros (pad C) = 1 := by
  have h := zeros_le_one _ ((allowed_pad C).mpr hc) ((finrank_pad C).trans hk)
  have h' := zeros_pad C
  omega

theorem full_support (C : Space 31) (hc : Allowed31 C)
    (hk : Module.finrank (ZMod 2) C = 10) : ∀ i : Fin 31, ∃ x : C, x.val i ≠ 0 := by
  let : Fintype C := Fintype.ofFinite C
  intro i
  by_contra! h
  have e : 0 < zeros31 C := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩⟩
  rw [(zero_count C hc hk).1] at e
  omega

theorem distinct_positions (C : Space 31) (hc : Allowed31 C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    ∀ i j : Fin 31, i ≠ j → ∃ x : C, x.val i ≠ x.val j := by
  intro i j ne
  by_contra! h
  have hp := (length32_pair_criterion (pad C) ((allowed_pad C).mpr hc)).mp
    ((finrank_pad C).trans hk)
  have eq (y : pad C) : y.val i.castSucc + y.val (Fin.last 31) =
      y.val j.castSucc + y.val (Fin.last 31) := by
    obtain ⟨x,rfl⟩ := (padEquiv C).surjective y
    simp only [padEquiv_val,pad_cast,h x]
  exact ne (Fin.castSucc_inj.mp (hp _ _ _ _ (Fin.castSucc_lt_last i)
    (Fin.castSucc_lt_last j) eq).1)

theorem spectrum (C : Space 31) (hc : Allowed31 C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    countAt31 C 12 = 310 ∧ countAt31 C 16 = 527 ∧ countAt31 C 20 = 186 := by
  have z := (zero_count C hc hk).2
  rcases Sharp32.spectrum _ ((allowed_pad C).mpr hc) ((finrank_pad C).trans hk) with h | h
  · have := h.1
    omega
  · rw [← count_pad,← count_pad,← count_pad]
    exact h.2

theorem parent (C : Space 31) (hc : Allowed31 C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    ExtendedAllowed (extension (pad C)) ∧ Module.finrank (ZMod 2) (extension (pad C)) = 11 :=
  extension_spec _ ((allowed_pad C).mpr hc) ((finrank_pad C).trans hk)

end
end ThreeWeight.General.Pad31

-- Place the two weight counts in a common module. Lean then shares the
-- finiteness witness in exactly the same way as the independent statement.
namespace ThreeWeight.General.Distance31
open Finset
open scoped Classical
noncomputable section
abbrev Word := Fin 31 → ZMod 2

/-- Hamming distance from a fixed vector, counted among the words of the code. -/
def neighbours (C : Space 31) (y : Word) (t : ℕ) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt (x.val + y) = t).card

end
end ThreeWeight.General.Distance31
