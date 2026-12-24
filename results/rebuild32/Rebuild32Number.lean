module
public import Rebuild32Switch

/-! Complete dichotomy between unique and ambiguous labelled reconstruction.
In exactly one case the alternative has a different permutation type. -/
@[expose] public section
namespace ThreeWeight.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

open Mass32 Deep32 Peer32
variable {C E U V : Space 32} {i j : Fin 32} {p : P}


def Ambiguous (C : Space 32) : Prop :=
  ∃ E, Family E ∧ low C = low E ∧ E ≠ C

theorem alt_not_equiv (x : Idx) (f : Equivalent C (Mark32.rep x)) :
    (∃ E, Family E ∧ low C = low E ∧ ¬ Equivalent C E) ↔ x.2 = 2 := by
  constructor
  · rintro ⟨E,e,h,r⟩
    obtain ⟨y,g⟩ := Mark32.covers _ e
    have ne : x ≠ y := by rintro rfl; exact r (f.trans g.symm)
    exact (labelled_cross f g h ne).2.1
  intro hx
  let y : Idx := (!x.1,2)
  have d := (diagram_iff y x).mpr (Or.inr ⟨rfl,hx⟩)
  obtain ⟨E,g,h⟩ := (d.trans (Diagram.same f.symm)).align
  refine ⟨E,carries_family g (valid y),h.symm,fun r => ?_⟩
  have z := congrArg Prod.fst (Mark32.unique x y (f.symm.trans (r.trans g.symm)))
  exact (by decide : ∀ b : Bool, b ≠ !b) x.1 z

theorem ambiguous_iff (x : Idx) (f : Equivalent C (Mark32.rep x)) :
    Ambiguous C ↔ Repeated C ∨ Bisect32.Triple C ∨ x.2 = 2 := by
  have c := carries_family f.symm (valid x)
  obtain ⟨i,a⟩ := c.2.2
  rw [← or_assoc,← repeated_closed c,← alt_not_equiv x f]
  constructor
  · rintro ⟨E,e,h,n⟩
    by_cases g : Equivalent C E
    · left
      have t := gap_low a h
      obtain ⟨d,m⟩ := split c e h a n
      have s : Equivalent (lift C i) (lift E i) :=
        (lift_side c a x f).trans (lift_side e t x (g.symm.trans f)).symm
      obtain ⟨j,k,ne,v⟩ := (swap_criterion d.1).mp ⟨d,s⟩
      rw [← m]
      exact ⟨j,k,ne,swap_common d.1 j k v⟩
    exact Or.inr ⟨E,e,h,g⟩
  rintro (r|⟨E,e,h,t⟩)
  · exact switched c a r
  exact ⟨E,e,h,by rintro rfl; exact t (Equivalent.refl _)⟩

theorem copies_value (c : Family C) : copies C = if Ambiguous C then 2 else 1 := by
  split
  · rename_i b
    obtain ⟨E,e,h,t⟩ := b
    obtain ⟨i,a⟩ := c.2.2
    have z := split c e h a t
    rw [copies_eq c,← z.2]
    exact z.1.double
  rename_i n
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨C,c,rfl⟩,?_⟩
  rintro ⟨E,e,h⟩
  exact Subtype.ext (by by_contra t; exact n ⟨E,e,h,t⟩)

def multi (i : Tag) := i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 8

theorem ambiguous_tag (x : Idx) (f : Equivalent C (Mark32.rep x)) :
    Ambiguous C ↔ multi x.2 := by
  rw [ambiguous_iff x f,(kind x C f).2.1,triple_shape x C f]
  unfold multi
  tauto

theorem copies_table (x : Idx) (f : Equivalent C (Mark32.rep x)) :
    copies C = if multi x.2 then 2 else 1 := by
  rw [copies_value (carries_family f.symm (valid x)),ambiguous_tag x f]

end
end ThreeWeight.General.Rebuild32
