module
public import Deep32Base
public import Deep32Fibres
public import DesignSpan32

/-! Covering radius at most 12 for every ten-dimensional distance-12 code of length 32. -/
@[expose] public section
namespace ThreeWeight.General.Deep32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- A new word cannot be more than twelve steps from the code:
otherwise all the minimum words of the extension are trapped in a hyperplane. -/
theorem bound (C : Space 32) (hd : far C) (hk : Module.finrank (ZMod 2) C = 10)
    (y : W) : distance C y ≤ 12 := by
  by_contra! h
  have out := outside (le_of_lt h)
  let D := insertWord C y
  have k : Module.finrank (ZMod 2) D = 11 := (insert_rank _ _ out).trans (by omega)
  have g : D ≤ C := by
    rw [← Design32.span_minimum D (insert_far C hd y (le_of_lt h)) k]
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨a,ha,t,ht,e⟩ := Submodule.mem_sup.mp hv.1
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp ht
    rcases Class32.bit b with rfl|rfl
    · rw [zero_smul,add_zero] at e
      exact e ▸ ha
    · rw [one_smul] at e
      have w := distance_le C y ⟨a,ha⟩
      change distance C y ≤ wt (a + y) at w
      rw [e,hv.2] at w
      exact (not_le.mpr h w).elim
  exact out (g ((show Submodule.span (ZMod 2) {y} ≤ D from le_sup_right)
    (Submodule.mem_span_singleton_self _)))

theorem radius_iff_extension (C : Space 32) (hd : far C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    (∃ y, distance C y = 12) ↔ ∃ D : Space 32, far D ∧
      Module.finrank (ZMod 2) D = 11 ∧ C ≤ D := by
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨D,hD,k,le,_⟩ := (far_iff_extension C hd hk y).mp (le_of_eq e.symm)
    exact ⟨D,hD,k,le⟩
  · rintro ⟨D,hD,k,le⟩
    have h : ¬D ≤ C := by
      intro g
      rw [le_antisymm g le,hk] at k
      contradiction
    obtain ⟨y,hy,no⟩ : ∃ y, y ∈ D ∧ y ∉ C := by
      by_contra! hh
      exact h (fun {_} hv => hh _ hv)
    exact ⟨y,le_antisymm (bound C hd hk _) (far_of_parent le hD y hy no)⟩

theorem layer_iff_flip (C : Space 32) (hw : Allowed C)
    (hk : Module.finrank (ZMod 2) C = 10) (y : W) :
    layer C y 12 ↔ y + ones ∈ C := by
  rw [layer_iff,← flip_end C hw hk y]
  exact ⟨fun e => le_of_eq e.symm,le_antisymm (bound C (allowed_far C hw) hk y)⟩

theorem deepest (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    (∀ y : W, ∃ x : C, wt (x.val + y) ≤ 12) ∧
    (∀ x : C, 12 ≤ wt (x.val + ones)) ∧
    (∀ y : W, (∀ x : C, 12 ≤ wt (x.val + y)) ↔ y + ones ∈ C) := by
  refine ⟨?_,(dist_ge C ones 12).mp ((flip_end C hw hk _).mpr ?_),?_⟩
  · intro y
    obtain ⟨x,hx⟩ := nearest C y
    exact ⟨x,hx.trans_le (bound C (allowed_far C hw) hk y)⟩
  · rw [cancelFun]; exact C.zero_mem
  · intro y; rw [← dist_ge,flip_end C hw hk]

theorem deepest_count (C : Space 32) (hw : Allowed C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    Nat.card {y : W // layer C y 12} = 1024 ∧
    Nat.card {s : W ⧸ C // ∃ y : W, C.mkQ y = s ∧ layer C y 12} = 1 := by
  let e : {y : W // layer C y 12} ≃ C := (Equiv.addRight ones).subtypeEquiv
    (fun y => layer_iff_flip C hw hk y)
  have h : Nat.card C = 1024 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),hk,Nat.card_eq_fintype_card,ZMod.card]
    decide
  have m := (Nat.card_congr e).trans h
  refine ⟨m,?_⟩
  rw [class_card,h] at m
  omega

theorem radius_criterion (C : Space 32) (hd : far C) (hk : Module.finrank (ZMod 2) C = 10)
    (hn : ones ∉ C) :
    (∃ y, distance C y = 12) ↔ Allowed C := by
  rw [characterized C hd hk hn]
  exact exists_congr fun y => ⟨fun e => le_of_eq e.symm,le_antisymm (bound C hd hk y)⟩

end
end ThreeWeight.General.Deep32
