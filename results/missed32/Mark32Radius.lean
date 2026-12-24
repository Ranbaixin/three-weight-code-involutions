module
public import Mark32Incident
public import Deep32Base

/-! The all-one vector is always a deep hole of the uncovered family. -/
@[expose] public section
namespace ThreeWeight.General.Bisect32
open Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

open Deep32 Mass32

theorem inventory (C : Space 32) (h : Family C) :
    (ZeroCol C ∧ Counts C 310 0 527 0 186 0) ∨
    (Repeated C ∧ Counts C 190 120 255 272 66 120) ∨
    (Projective C ∧ Triple C ∧ Counts C 158 152 255 272 98 88) ∨
    (Projective C ∧ ¬Triple C ∧ Counts C 150 160 271 256 90 96) := by
  obtain ⟨j,g⟩ := covers C h
  have t := (transfer g j.2).mpr (model_table j.1 j.2)
  obtain ⟨z,r,p⟩ := kind j C g
  have k : Triple C ↔ paired j.2 = true ∧ j.2 ≠ 3 :=
    (show Triple C ↔ Triple (Mark32.rep j) from
      ⟨triple_pull g.symm,triple_pull g⟩).trans (incident _ _)
  unfold Table at t
  split at t
  · exact Or.inl ⟨z.mpr (by assumption),t⟩
  right
  split at t
  · exact Or.inl ⟨r.mpr (by assumption),t⟩
  right
  have a := p.mpr ⟨by assumption,by assumption⟩
  split at t
  · exact Or.inl ⟨a,k.mpr ⟨by assumption,by assumption⟩,t⟩
  · exact Or.inr ⟨a,fun h' => (by assumption : ¬paired j.2 = true) (k.mp h').1,t⟩

theorem has_weight {C : Space 32} {n : ℕ} (h : 0 < countAt C n) :
    ∃ x : C, wt x.val = n := by
  let : Fintype C := Fintype.ofFinite C
  obtain ⟨x,hx⟩ := Finset.card_pos.mp h
  exact ⟨x,(Finset.mem_filter.mp hx).2⟩

theorem family_max (C : Space 32) (h : Family C) :
    (ZeroCol C ∧ Allowed C ∧ 0 < countAt C 20) ∨ (¬ZeroCol C ∧ 0 < countAt C 21) := by
  obtain ⟨j,g⟩ := covers C h
  have t := (transfer g j.2).mpr (model_table j.1 j.2)
  have z := (kind j C g).1
  unfold Table Counts at t
  split at t
  · rename_i e
    left
    refine ⟨z.mpr e,g.symm.allowed ?_,by omega⟩
    rw [Mark32.rep,e,model_zero]
    exact (base_spec _).1
  · right
    exact ⟨fun h' => (by assumption : j.2 ≠ 0) (z.mp h'),by split_ifs at t <;> omega⟩

theorem radius (C : Space 32) (h : Family C) :
    (∀ y, distance C y ≤ distance C ones) ∧
    distance C ones = if ZeroCol C then 12 else 11 := by
  have avoid : ones ∉ C := by
    intro he
    have z := all_weights C h ones he
    rw [wt_ones] at z
    omega
  have low : 11 ≤ distance C ones := by
    apply (dist_ge _ _ _).mpr
    intro x
    have z := all_weights C h x.val x.property
    have t := wt_flip x.val
    omega
  rcases family_max C h with ⟨hz,ha,t⟩|⟨hz,t⟩
  · rw [ite_eq_left hz]
    have bound (y : W) : distance C y ≤ 12 := by
      by_cases hy : 12 ≤ distance C y
      · have m := ((flip_end C ha h.2.1 y).mp hy)
        obtain ⟨x,hx⟩ := has_weight t
        have q := distance_le C y ⟨_,C.add_mem x.property m⟩
        change distance C y ≤ wt (x.val + (y + ones) + y) at q
        rw [add_comm y ones,add_assoc x.val,add_assoc ones,Class32.cancelFun,add_zero] at q
        have f := wt_flip x.val
        omega
      · omega
    have b := (flip_end C ha h.2.1 ones).mpr (by rw [Class32.cancelFun]; exact C.zero_mem)
    exact ⟨fun y => (bound y).trans b,le_antisymm (bound _) b⟩
  · rw [ite_eq_right hz]
    obtain ⟨x,hx⟩ := has_weight t
    have out : ¬Allowed C := by
      intro ha
      have ne : x ≠ 0 := by rintro rfl; simp [wt] at hx
      have a := ha x ne
      omega
    have bound (y : W) : distance C y ≤ 11 := by
      by_contra! hy
      exact out (((far_iff_flip C h.1 h.2.1 avoid y).mp hy).1)
    exact ⟨fun y => (bound y).trans low,le_antisymm (bound _) low⟩

end
end ThreeWeight.General.Bisect32
