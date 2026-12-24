module
public import Mass32Defs

/-! Count genuine quotient classes of any translation-stable property. -/
@[expose] public section
namespace ThreeWeight.General.Deep32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev cells (C : Space 32) (P : W → Prop) :=
  {s : W ⧸ C // ∃ y : W, C.mkQ y = s ∧ P y}

theorem split_fibres (C : Space 32) (P : W → Prop)
    (stable : ∀ (y : W) (x : C), P y → P (x.val + y)) :
    Nat.card {y : W // P y} = Nat.card (cells C P) * Nat.card C := by
  choose rep eq sat using fun s : cells C P => s.property
  let glue : cells C P × C → {y : W // P y} :=
    fun p => ⟨p.2.val + rep p.1,stable _ _ (sat p.1)⟩
  have fst (s : cells C P) (x : C) : C.mkQ (glue (s,x)).val = s.val := by
    change C.mkQ (x.val + rep s) = _
    have e : C.mkQ x.val = 0 := (Submodule.Quotient.mk_eq_zero C).mpr x.property
    rw [map_add,e,zero_add,eq]
  have inj : Function.Injective glue := by
    rintro ⟨s,x⟩ ⟨t,z⟩ h
    have e : s = t := Subtype.ext
      ((fst s x).symm.trans ((congrArg (fun a => C.mkQ (Subtype.val a)) h).trans (fst t z)))
    subst t
    have k : x.val + rep s = z.val + rep s := congrArg Subtype.val h
    rw [show x = z from Subtype.ext (add_right_cancel k)]
  have sur : Function.Surjective glue := by
    rintro ⟨y,hy⟩
    let s : cells C P := ⟨C.mkQ y,y,rfl,hy⟩
    have hy' : y - rep s ∈ C := (Submodule.Quotient.eq C).mp (eq s).symm
    refine ⟨(s,⟨_,hy'⟩),Subtype.ext ?_⟩
    exact sub_add_cancel _ _
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective glue ⟨inj,sur⟩)).symm

theorem shift_layer (D : Space 32) (j : ℕ) (y : W) (x : D) (h : layer D y j) :
    layer D (x.val + y) j := by
  constructor
  · intro z
    rw [← add_assoc]
    exact h.1 (z+x)
  · obtain ⟨z,hz⟩ := h.2
    refine ⟨z+x,?_⟩
    change wt (z.val + x.val + (x.val + y)) = _
    rwa [← add_assoc,add_assoc z.val,cancelFun,add_zero]

theorem class_card (D : Space 32) (j : ℕ) :
    Nat.card {y : W // layer D y j} =
      Nat.card {s : W ⧸ D // ∃ y : W, D.mkQ y = s ∧ layer D y j} * Nat.card D :=
  split_fibres D _ (shift_layer D j)

end
end ThreeWeight.General.Deep32
