module
public import Good0
public import Good1
public import Good4
public import Good5

/-! Exactly four affine classes at signed sum -184 on nine binary coordinates. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Finset

def catalog : Finset (Fin 8) := {0,1,4,5}

theorem catalog_mem (i : Fin 8) : i ∈ catalog ↔ topFour i := by
  simp [catalog,topFour]

def label (i : Fin 8) : ℕ :=
  if i=0 then 303 else if i=1 then 343 else if i=4 then 301 else 323

theorem label_inj : ∀ i j : Fin 8, i ∈ catalog → j ∈ catalog →
    label i=label j → i=j := by decide +kernel

theorem entries {i : Fin 8} (h : i ∈ catalog) :
    admissible (representative i) ∧ score (representative i)=label i := by
  rcases (catalog_mem i).mp h with rfl|rfl|rfl|rfl
  · exact ⟨good0,score0⟩
  · exact ⟨good1,score1⟩
  · exact ⟨good4,score4⟩
  · exact ⟨good5,score5⟩

def represents (g : V → ℤ) (i : Fin 8) : Prop :=
  ∃ (e : Unrestricted.Change) (a : V), ∀ x, g (e (x+a))=representative i x

theorem carries_label {g : V → ℤ} {i : Fin 8}
    (hi : i ∈ catalog) (h : represents g i) : score g=label i := by
  obtain ⟨e,a,h⟩ := h
  exact (score_eq e a h).trans (entries hi).2

theorem separated {i j : Fin 8} (hi : i ∈ catalog) (hj : j ∈ catalog)
    (eq : represents (representative i) j) : i=j :=
  label_inj i j hi hj ((entries hi).2.symm.trans (carries_label hj eq))

theorem exact_classification :
    catalog.card=4 ∧
    (∀ i ∈ catalog, admissible (representative i)) ∧
    ∀ g : V → ℤ, admissible g → ∃! i, i ∈ catalog ∧ represents g i := by
  refine ⟨by decide +kernel,fun _ h => (entries h).1,?_⟩
  rintro g ⟨s,q,t⟩
  obtain ⟨i,e,a,hi,eq⟩ := four_covered g s q t
  have m := (catalog_mem i).mpr hi
  have r : represents g i := ⟨e,a,eq⟩
  refine ⟨i,⟨m,r⟩,?_⟩
  rintro j ⟨mj,rj⟩
  exact label_inj j i mj m ((carries_label mj rj).symm.trans (carries_label m r))

end ThreeWeight.Unrestricted.Four
