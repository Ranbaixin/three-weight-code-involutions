module
public import Rebuild32Group

/-! Unmarked minimum-word designs and their complete labelled mass. -/
@[expose] public section
namespace ThreeWeight.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

open Mass32 Deep32 Peer32
variable {C E U V : Space 32} {i j : Fin 32} {p : P}


def codeAt (i : Fin 19) : Idx :=
  ![(false,0),(false,1),(false,2),(false,3),(false,4),(false,5),(false,6),
    (false,7),(false,8),(false,9),(true,0),(true,1),(true,3),(true,4),
    (true,5),(true,6),(true,7),(true,8),(true,9)] i

theorem nineteen :
    ∃ r : Fin 19 → Space 32, (∀ i, Family (r i)) ∧
      (∀ i j, Diagram (r i) (r j) → i = j) ∧
      ∀ C, Family C → ∃ i, Diagram C (r i) := by
  refine ⟨fun i => Mark32.rep (codeAt i),fun _ => valid _,?_,?_⟩
  · intro i j e
    exact (by decide +kernel : ∀ i j : Fin 19,
      codeAt i = codeAt j ∨ ((codeAt i).2 = 2 ∧ (codeAt j).2 = 2) → i = j)
      i j ((diagram_iff _ _).mp e)
  intro C c
  obtain ⟨x,f⟩ := Mark32.covers _ c
  obtain ⟨i,h⟩ := (by decide +kernel : ∀ x : Idx, ∃ i : Fin 19,
    x = codeAt i ∨ (x.2 = 2 ∧ (codeAt i).2 = 2)) x
  exact ⟨i,(Diagram.same f).trans ((diagram_iff _ _).mpr h)⟩

def countCodes (s : Set W) := Nat.card {E : Space 32 // Family E ∧ low E = s}

theorem count_eq (C : Space 32) : countCodes (low C) = copies C := by
  unfold countCodes copies Codes
  have t : (fun E : Space 32 => Family E ∧ low E = low C) =
      fun E => Family E ∧ low C = low E := by
    funext E
    exact propext (and_congr Iff.rfl eq_comm)
  exact congrArg (fun r : Space 32 → Prop => Nat.card (Subtype r)) t

abbrev Designs (n : ℕ) := {s : Set W // countCodes s = n}

theorem fibres (n : ℕ) :
    Nat.card {C : Space 32 // Family C ∧ copies C = n} = Nat.card (Designs n) * n := by
  let : Finite (Space 32) := Hyper32.finite_spaces
  let F (s : Designs n) := {E : Space 32 // Family E ∧ low E = s.val}
  let f : (Σ s : Designs n, F s) → {C : Space 32 // Family C ∧ copies C = n} :=
    fun ⟨s,E⟩ => ⟨E.val,E.property.1,by rw [← count_eq,E.property.2]; exact s.property⟩
  have inj : Function.Injective f := by
    rintro ⟨s,E⟩ ⟨t,D⟩ h
    have e : E.val = D.val := congrArg Subtype.val h
    have st : s = t := Subtype.ext (E.property.2.symm.trans ((congrArg low e).trans D.property.2))
    subst t
    have eq : E = D := Subtype.ext e
    rw [eq]
  have sur : Function.Surjective f := by
    rintro ⟨C,c,k⟩
    exact ⟨⟨⟨low C,(count_eq _).trans k⟩,⟨C,c,rfl⟩⟩,rfl⟩
  have b := Nat.card_eq_of_bijective f ⟨inj,sur⟩
  let : Fintype (Designs n) := Fintype.ofFinite _
  rw [← b,Nat.card_sigma]
  have each (s : Designs n) : Nat.card (F s) = n := s.property
  simp only [each,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

instance (i : Tag) : Decidable (multi i) := by unfold multi; infer_instance

def takeOne (i : Tag) : Bool := ![true,true,false,false,true,false,true,false,false,true] i

theorem single_mass : Nat.card (Designs 1) * 155 = 994 * Nat.factorial 32 := by
  have h := Mark32.mass (fun C => copies C = 1) takeOne (by
    intro x D d
    rw [copies_table x d]
    have y : ∀ i : Tag, (if multi i then 2 else 1) = 1 ↔ takeOne i = true := by
      decide +kernel
    have t := y x.2
    by_cases l : multi x.2
    · rw [ite_eq_left l] at t ⊢; exact t
    rw [ite_eq_right l] at t ⊢; exact t)
  rw [fibres,mul_one] at h
  exact h.trans (congrArg (· * Nat.factorial 32)
    (by decide +kernel : (∑ j, if takeOne j then coeff j else 0) = 994))

theorem double_mass : Nat.card (Designs 2) * 310 = 1023 * Nat.factorial 32 := by
  have h := Mark32.mass (fun C => copies C = 2) (fun i => !takeOne i) (by
    intro x D d
    rw [copies_table x d]
    have y : ∀ i : Tag, (if multi i then 2 else 1) = 2 ↔ (!takeOne i) = true := by
      decide +kernel
    have t := y x.2
    by_cases l : multi x.2
    · rw [ite_eq_left l] at t ⊢; exact t
    rw [ite_eq_right l] at t ⊢; exact t)
  rw [fibres,mul_assoc] at h
  exact h.trans (congrArg (· * Nat.factorial 32)
    (by decide +kernel : (∑ j, if !takeOne j then coeff j else 0) = 1023))

end
end ThreeWeight.General.Rebuild32
