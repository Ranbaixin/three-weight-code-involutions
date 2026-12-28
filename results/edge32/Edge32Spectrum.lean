module
public import Edge32Base

/-! A complete weight distribution on natural indices, and the covering-radius
criterion used for both counterexamples. -/
@[expose] public section
namespace ThreeWeight.General.Edge32
open Finset Sep32 Sharp32 Sharp32.Orbit32 Mass32 Deep32 Hyper32
open Hit32 (transversals bits)
open Odd32 (I digits pop pop_eq addTable)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def frequency (t : ℕ) : ℕ :=
  if t = 0 then 1 else if t = 12 then 150 else if t = 13 then 160 else
  if t = 16 then 271 else if t = 17 then 256 else if t = 20 then 90 else
  if t = 21 then 96 else 0

def Spectrum (C : Space 32) : Prop := ∀ t : ℕ, countAt C t = frequency t

def Radius (C : Space 32) (r : ℕ) : Prop :=
  (∀ y : W, ∃ x : C, wt (x.val + y) ≤ r) ∧ ∃ y : W, layer C y r

def Example (C : Space 32) : Prop :=
  far C ∧ Module.finrank B C = 10 ∧ Projective C ∧
    (∃ x : C, wt x.val = 12) ∧ Spectrum C ∧ transversals C = 10085 ∧
    ¬ Liftable C ∧ Radius C 11 ∧ layer C ones 11

abbrev supportTest (l q : ℕ) :=
  ∀ a b : I,
    let j := pop (bits l q a b)
    j = 0 ∨ j = 12 ∨ j = 13 ∨ j = 16 ∨ j = 17 ∨ j = 20 ∨ j = 21

abbrev histogramTest (l q : ℕ) :=
  histogram l q 0 = 1 ∧ histogram l q 12 = 150 ∧ histogram l q 13 = 160 ∧
  histogram l q 16 = 271 ∧ histogram l q 17 = 256 ∧ histogram l q 20 = 90 ∧
  histogram l q 21 = 96

theorem distribution {C : Space 32} {l q : ℕ}
    (hl : addTable l) (hq : addTable q) (s : sparse l q)
    (span : ∀ x : W, x ∈ C ↔ ∃ a b : I, x = digits (bits l q a b))
    (ok : supportTest l q) (vals : histogramTest l q) :
    far C ∧ Module.finrank B C = 10 ∧ Spectrum C := by
  obtain ⟨hc,kc,h⟩ := encoder hl hq s span
  obtain ⟨a0,a12,a13,a16,a17,a20,a21⟩ := vals
  refine ⟨hc,kc,?_⟩
  intro t
  unfold frequency
  split_ifs with h0 h12 h13 h16 h17 h20 h21
  · rw [h0,h,a0]
  · rw [h12,h,a12]
  · rw [h13,h,a13]
  · rw [h16,h,a16]
  · rw [h17,h,a17]
  · rw [h20,h,a20]
  · rw [h21,h,a21]
  unfold countAt
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have wtEq := (mem_filter.mp hx).2
  obtain ⟨a,b,e⟩ := (span _).mp x.property
  have listed := ok a b
  dsimp only at listed
  rw [e,← pop_eq] at wtEq
  omega

theorem has_weight {C : Space 32} (s : Spectrum C) {t : ℕ} (h : 0 < frequency t) :
    ∃ x : C, wt x.val = t := by
  rw [← s t] at h
  obtain ⟨x,hx⟩ := card_pos.mp h
  exact ⟨x,(mem_filter.mp hx).2⟩

theorem not_liftable {C : Space 32} (s : Spectrum C) : ¬ Liftable C := by
  rintro ⟨D,hD,kD,sub⟩
  obtain ⟨x,hx⟩ := has_weight s (t := 13) (by decide)
  let w : D := ⟨x.val,sub x.property⟩
  have hw : wt w.val = 13 := hx
  have ne : w ≠ 0 := by
    intro e
    rw [e] at hw
    simp [wt] at hw
  have no : w.val ≠ ones := by
    intro e
    rw [e,wt_ones] at hw
    contradiction
  rcases (Parent32.forced D hD kD).2 w ne no with h|h|h <;> omega

/-- On these parameters the radius is twelve exactly for extendible codes. -/
theorem radius_twelve_iff (C : Space 32) (hd : far C) (hk : Module.finrank B C = 10) :
    Radius C 12 ↔ Liftable C := by
  have cover (y : W) : ∃ x : C, wt (x.val + y) ≤ 12 := by
    obtain ⟨x,hx⟩ := nearest C y
    exact ⟨x,hx.trans_le (bound C hd hk y)⟩
  unfold Radius
  rw [and_iff_right cover]
  simp_rw [layer_iff]
  exact radius_iff_extension C hd hk

/-- Weight 21 occurs, and every word has weight at most 21. -/
theorem ones_layer {C : Space 32} (s : Spectrum C) : layer C ones 11 := by
  let : Fintype C := Fintype.ofFinite C
  constructor
  · intro x
    have pos : 0 < countAt C (wt x.val) :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    rw [s _] at pos
    have upper : wt x.val ≤ 21 := by
      unfold frequency at pos
      split_ifs at pos <;> omega
    have h := wt_flip x.val
    omega
  · obtain ⟨x,hx⟩ := has_weight s (t := 21) (by decide)
    have h := wt_flip x.val
    exact ⟨x,by omega⟩

theorem radius_eleven {C : Space 32} (hd : far C) (hk : Module.finrank B C = 10)
    (s : Spectrum C) : Radius C 11 := by
  refine ⟨?_,ones,ones_layer s⟩
  intro y
  obtain ⟨x,hx⟩ := nearest C y
  have b := bound C hd hk y
  have ne : distance C y ≠ 12 :=
    fun e => not_liftable s ((radius_iff_extension C hd hk).mp ⟨y,e⟩)
  exact ⟨x,by omega⟩

theorem example_of {C : Space 32} (h : far C ∧ Module.finrank B C = 10 ∧ Spectrum C)
    (p : Projective C) (t : transversals C = 10085) : Example C := by
  obtain ⟨hd,hk,s⟩ := h
  exact ⟨hd,hk,p,has_weight s (by decide),s,t,not_liftable s,radius_eleven hd hk s,ones_layer s⟩

end
end ThreeWeight.General.Edge32
