module
public import Mark32Orbit

/-! Classification up to all coordinate permutations, without keeping
the uncovered position marked. -/
@[expose] public section
namespace ThreeWeight.General.Mark32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

abbrev Idx := Bool × Tag

def Family (C : Space 32) : Prop :=
  (∀ x : C, x ≠ 0 → 12 ≤ wt x.val) ∧ Module.finrank B C = 10 ∧
  ∃ i, uncovered C i

theorem carries_family {C E : Space 32} (g : Equivalent C E) (h : Family C) : Family E := by
  refine ⟨far_transport g h.1,g.finrank.symm.trans h.2.1,?_⟩
  obtain ⟨i,hi⟩ := h.2.2
  obtain ⟨p,hp⟩ := g.symm
  exact ⟨p i,uncovered_of_parity (parity_pull
    ((uncovered_iff _ h.1 h.2.1 i).mp hi) hp)⟩

def rep (j : Idx) := model j.1 j.2

theorem model_parity (e : Bool) (i : Tag) : parityAt (model e i) 0 :=
  marked_parity _ (base_spec e).1 (base_spec e).2 (base_zero e) _

theorem valid (j : Idx) : Family (rep j) := by
  have h := marked_over _ (base_spec j.1).1 (base_spec j.1).2 (base_zero j.1) (enc (sample j.2))
  exact ⟨h.1,h.2.1,0,uncovered_of_parity (model_parity j.1 j.2)⟩

theorem unique (u v : Idx) (g : Equivalent (rep u) (rep v)) : u = v := by
  obtain ⟨e,i⟩ := u
  obtain ⟨f,j⟩ := v
  cases e <;> cases f
  · exact Prod.ext rfl (model_distinct false i j g)
  · exact (marked_separate (enc (sample i)) (enc (sample j)) g).elim
  · exact (marked_separate (enc (sample j)) (enc (sample i)) g.symm).elim
  · exact Prod.ext rfl (model_distinct true i j g)

theorem covers (C : Space 32) (h : Family C) : ∃ j : Idx, Equivalent C (rep j) := by
  obtain ⟨i,hi⟩ := h.2.2
  rcases (marked_exhaustion _ h.1 h.2.1 i).mp hi with ⟨a,ha⟩|⟨a,ha⟩
  · obtain ⟨j,hj⟩ := model_exhaustion false a
    exact ⟨(false,j),ha.equivalent.trans hj⟩
  · obtain ⟨j,hj⟩ := model_exhaustion true a
    exact ⟨(true,j),ha.equivalent.trans hj⟩

theorem class_iff (C : Space 32) :
    Family C ↔ ∃! j : Idx, Equivalent C (rep j) := by
  constructor
  · intro hc
    obtain ⟨i,hi⟩ := covers C hc
    exact ⟨i,hi,fun j hj => unique j i (hj.symm.trans hi)⟩
  · rintro ⟨j,hj,_⟩
    exact carries_family hj.symm (valid j)

theorem model_projective (e : Bool) (i : Tag) : Projective (model e i) ↔ i ≠ 0 ∧ i ≠ 3 := by
  unfold model liftCode
  rw [marked_projective_iff _ (base_spec e).1 (base_spec e).2 (base_zero e)]
  simp only [Ne,zero_mark]
  constructor
  · exact fun h => ⟨h.1,fun he => by
      obtain ⟨j,hj,u⟩ := (repeats e i).mpr he
      exact h.2 j hj u⟩
  · exact fun h => ⟨h.1,fun j hj g => h.2 ((repeats e i).mp ⟨j,hj,g⟩)⟩

theorem model_uncovered (e : Bool) (i : Tag) :
    Nat.card {t // uncovered (model e i) t} = if i = 3 then 2 else 1 := by
  have h := valid (e,i)
  have same : uncovered (model e i) = parityAt (model e i) :=
    funext fun t => propext (uncovered_iff _ h.1 h.2.1 t)
  rw [same]
  unfold model liftCode
  rw [marked_parity_count _ (base_spec e).1 (base_spec e).2 (base_zero e)]
  simp only [repeats]

end
end ThreeWeight.General.Mark32
