module
public import Hyper32Encoder
public import Hyper32Rep
public import Hit32

/-! A single coordinate is determined by parity. Clearing this coordinate
recovers a three-weight code, compatibly with coordinate equivalences. -/
@[expose] public section
namespace ThreeWeight.General.Edge32
open Finset Sep32 Sharp32 Sharp32.Orbit32 Mass32 Deep32 Hyper32
open Hit32 (transversals bits)
open Odd32 (I digits pop pop_eq)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

/-- Retain the 32 positions and replace column zero by the sixth basis vector. -/
def change (r : Rows) : Rows :=
  fun i j => if j = 0 then (if i = 6 then 1 else 0) else r i j

def modified (r : Rows) : Space 32 := shifted (change r) 0

def parityAt (C : Space 32) (i : I) : Prop :=
  ∀ w ∈ C, w i = 0 ↔ wt w % 2 = 0

def clear : W →ₗ[B] W where
  toFun w i := if i = 0 then 0 else w i
  map_add' x y := by funext i; by_cases e : i = 0 <;> simp [e]
  map_smul' c x := by funext i; by_cases e : i = 0 <;> simp [e]

theorem restore (r : Rows) (hz : ∀ i : Fin 10, r i.succ 0 = 0) :
    (modified r).map clear = shifted r 0 := by
  have eq : clear ∘ row (change r) 0 = row r 0 := by
    funext i j
    by_cases h : j = 0 <;> simp [clear,row,change,h,hz]
  unfold modified shifted
  rw [Submodule.map_span]
  have image : clear '' Set.range (row (change r) 0) =
      Set.range (clear ∘ row (change r) 0) := by
    ext w
    constructor
    · rintro ⟨x,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩,rfl⟩
  rw [image,eq]

theorem parity_unique (C : Space 32) (hp : Projective C)
    {i j : I} (a : parityAt C i) (b : parityAt C j) : i = j := by
  by_contra h
  obtain ⟨x,ne⟩ := hp.2 i j h
  have e := (a x.val x.property).trans (b x.val x.property).symm
  exact ne ((by decide : ∀ u v : ZMod 2, (u = 0 ↔ v = 0) → u = v) _ _ e)

theorem clear_pull (p : P) (fix : p 0 = 0) (w : W) :
    clear (pull p w) = pull p (clear w) := by
  funext i
  have e : p i = 0 ↔ i = 0 :=
    ⟨fun h => p.injective (h.trans fix.symm),fun h => h.symm ▸ fix⟩
  change (if i = 0 then 0 else w (p i)) = if p i = 0 then 0 else w (p i)
  simp only [e]

theorem cleared {C E : Space 32} (hp : Projective C)
    (hc : parityAt C 0) (he : parityAt E 0) (eq : Equivalent C E) :
    Equivalent (C.map clear) (E.map clear) := by
  obtain ⟨p,hp'⟩ := eq
  have t : parityAt C (p 0) := by
    intro w hw
    have z := he (pull p w) ((hp' w).mp hw)
    rw [pull_weight] at z
    exact z
  have fix := parity_unique C hp t hc
  refine ⟨p,fun w => ?_⟩
  change w ∈ C.map clear ↔ pull p w ∈ E.map clear
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨pull p v,(hp' v).mp hv,clear_pull p fix v⟩
  · rintro ⟨v,hv,hw⟩
    let z := (pull p).symm v
    have ez : pull p z = v := (pull p).apply_symm_apply _
    refine ⟨z,(hp' z).mpr (show pull p z ∈ E by rw [ez]; exact hv),?_⟩
    apply (pull p).injective
    rwa [← clear_pull p fix,ez]

/-- The two original codes have different four-position statistics. -/
theorem separate (hp : Projective (modified rows3))
    (hc : parityAt (modified rows3) 0) (he : parityAt (modified rows5) 0) :
    ¬ Equivalent (modified rows3) (modified rows5) := by
  intro eq
  have h := cleared hp hc he eq
  rw [restore rows3 (by decide +kernel),restore rows5 (by decide +kernel)] at h
  have a := Hit32.invariant h
  change transversals (rep 1) = transversals (rep 3) at a
  rw [Hit32.Check1.answer,Hit32.Check3.answer] at a
  contradiction

abbrev ColTest (r : Rows) :=
  (∀ j : I, ∃ i : Fin 10, row (change r) 0 i j ≠ 0) ∧
  ∀ j k : I, j ≠ k → ∃ i : Fin 10, row (change r) 0 i j ≠ row (change r) 0 i k

theorem projective (r : Rows) (h : ColTest r) : Projective (modified r) := by
  constructor
  · intro j
    obtain ⟨i,hi⟩ := h.1 j
    exact ⟨⟨_,row_mem (change r) 0 i⟩,hi⟩
  · intro j k ne
    obtain ⟨i,hi⟩ := h.2 j k ne
    exact ⟨⟨_,row_mem (change r) 0 i⟩,hi⟩

abbrev ParityTest (l q : ℕ) :=
  ∀ a b : I, ((bits l q a b).testBit 0 = false ↔ pop (bits l q a b) % 2 = 0)

theorem parity {C : Space 32} {l q : ℕ}
    (span : ∀ x : W, x ∈ C ↔ ∃ a b : I, x = digits (bits l q a b))
    (h : ParityTest l q) : parityAt C 0 := by
  intro w hw
  obtain ⟨a,b,rfl⟩ := (span w).mp hw
  have hh := h a b
  rw [pop_eq] at hh
  rw [← hh]
  simp [digits]

end
end ThreeWeight.General.Edge32
