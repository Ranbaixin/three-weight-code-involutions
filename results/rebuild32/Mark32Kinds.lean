module
public import Mark32Mass

/-! The zero, repeated and projective parts in labelled coordinates. -/
@[expose] public section
namespace ThreeWeight.General.Mark32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def ZeroCol (C : Space 32) : Prop := ∃ i, ∀ w ∈ C, w i = 0

def Repeated (C : Space 32) : Prop := ∃ i j, i ≠ j ∧ ∀ w ∈ C, w i = w j

theorem projective_iff (C : Space 32) :
    Projective C ↔ ¬ ZeroCol C ∧ ¬ Repeated C := by
  constructor
  · rintro ⟨z,d⟩
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨w,hw⟩ := z i
      exact hw (hi w.val w.property)
    · rintro ⟨i,j,ne,h⟩
      obtain ⟨w,hw⟩ := d i j ne
      exact hw (h w.val w.property)
  · rintro ⟨z,d⟩
    constructor
    · intro i
      by_contra! h
      exact z ⟨i,fun w hw => h ⟨w,hw⟩⟩
    · intro i j ne
      by_contra! h
      exact d ⟨i,j,ne,fun w hw => h ⟨w,hw⟩⟩

theorem zero_pull {C E : Space 32} (g : Equivalent C E) (z : ZeroCol E) : ZeroCol C := by
  obtain ⟨p,hp⟩ := g
  obtain ⟨i,t⟩ := z
  exact ⟨p i,fun w hw => t _ ((hp w).mp hw)⟩

theorem repeated_pull {C E : Space 32} (g : Equivalent C E) (z : Repeated E) :
    Repeated C := by
  obtain ⟨p,hp⟩ := g
  obtain ⟨i,j,ne,t⟩ := z
  exact ⟨p i,p j,fun h => ne (p.injective h),fun w hw => t _ ((hp w).mp hw)⟩

theorem zero_code (e : Bool) (i : Tag) : ZeroCol (model e i) ↔ i = 0 := by
  have h := valid (e,i)
  have hi := uncovered_of_parity (model_parity e i)
  have g : (∀ w ∈ model e i, w 0 = 0) ↔ i = 0 :=
    (marked_zero_iff _ (base_spec e).2 _).trans (zero_mark i)
  constructor
  · rintro ⟨k,hk⟩
    have hk' : uncovered (model e i) k := fun w hw _ => hk w hw
    have eq := (uncovered_iff_same _ h.1 h.2.1 hi k).mp hk'
    exact g.mp fun w hw => (eq w hw).symm.trans (hk w hw)
  · exact fun t => ⟨0,g.mpr t⟩

theorem repeat_code (e : Bool) (i : Tag) : Repeated (model e i) ↔ i = 3 := by
  have h := valid (e,i)
  have hi := uncovered_of_parity (model_parity e i)
  constructor
  · rintro ⟨j,k,ne,u⟩
    apply (repeats e i).mp
    by_cases t : j = 0
    · subst j
      exact ⟨k,ne.symm,(marked_repeat_iff _ (base_spec e).2 _ ne.symm).mp u⟩
    by_cases r : k = 0
    · subst k
      exact ⟨j,ne,(marked_repeat_iff _ (base_spec e).2 _ ne).mp (fun w hw => (u w hw).symm)⟩
    exact (ne (distinct_off _ h.1 h.2.1 hi t r u)).elim
  · intro t
    obtain ⟨j,hj,u⟩ := (repeats e i).mpr t
    exact ⟨0,j,hj.symm,(marked_repeat_iff _ (base_spec e).2 _ hj).mpr u⟩

theorem kind (j : Idx) (C : Space 32) (h : Equivalent C (rep j)) :
    (ZeroCol C ↔ j.2 = 0) ∧ (Repeated C ↔ j.2 = 3) ∧
    (Projective C ↔ j.2 ≠ 0 ∧ j.2 ≠ 3) := by
  have z : ZeroCol C ↔ j.2 = 0 :=
    (Iff.intro (zero_pull h.symm) (zero_pull h)).trans (zero_code _ _)
  have r : Repeated C ↔ j.2 = 3 :=
    (Iff.intro (repeated_pull h.symm) (repeated_pull h)).trans (repeat_code _ _)
  exact ⟨z,r,by rw [projective_iff,z,r]⟩

theorem labelled_types :
    Nat.card {C : Space 32 // Family C ∧ ZeroCol C} * 155 = 2 * Nat.factorial 32 ∧
    Nat.card {C : Space 32 // Family C ∧ Repeated C} * 155 = 31 * Nat.factorial 32 ∧
    Nat.card {C : Space 32 // Family C ∧ Projective C} * 155 = 1984 * Nat.factorial 32 := by
  have z := mass ZeroCol (fun i => decide (i = 0))
    (fun j C h => (kind j C h).1.trans decide_eq_true_iff.symm)
  have r := mass Repeated (fun i => decide (i = 3))
    (fun j C h => (kind j C h).2.1.trans decide_eq_true_iff.symm)
  have p := mass Projective (fun i => decide (i ≠ 0 ∧ i ≠ 3))
    (fun j C h => (kind j C h).2.2.trans decide_eq_true_iff.symm)
  refine ⟨z.trans ?_,r.trans ?_,p.trans ?_⟩ <;> congr 1

end
end ThreeWeight.General.Mark32
