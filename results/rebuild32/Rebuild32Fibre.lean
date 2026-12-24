module
public import Rebuild32Construct

/-! The fibre over a labelled minimum-word family is in bijection with
the optimal extensions of its closed span. -/
@[expose] public section
namespace ThreeWeight.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

open Mass32 Deep32 Peer32
variable {C E U V : Space 32} {i j : Fin 32} {p : P}


theorem realize (c : Family C) (a : uncovered C i) (v : Optimal V) (l : closure C ≤ V) :
    ∃ E : Space 32, Family E ∧ low C = low E ∧ lift E i = V := by
  by_cases eq : V = lift C i
  · exact ⟨C,c,rfl,eq.symm⟩
  obtain ⟨nz,w,b,d,z⟩ := extra c a v l eq
  let E := insertWord (EvenPart C) (raise i w)
  have ge := heavy_add c a v l b d z
  have df : 12 ≤ distance (EvenPart C) (raise i w) :=
    (dist_ge _ _ _).mpr fun x => Nat.le_trans (by decide : 12 ≤ 13) (ge x)
  have sub : EvenPart C ≤ C := Submodule.span_le.mpr (fun _ hb => hb.1)
  have fe : far (EvenPart C) := by
    intro x nx
    apply c.1 ⟨x.val,sub x.property⟩
    exact fun h => nx (Subtype.ext (congrArg (fun y : C => y.val) h))
  have same : low C = low E := by
    ext u
    refine ⟨fun r => ⟨(show EvenPart C ≤ E from le_sup_left) (Submodule.subset_span r),r.2⟩,?_⟩
    rintro ⟨hu,de⟩
    rcases insert_dichotomy (U := EvenPart C) hu with g|⟨x,rfl⟩
    · exact ⟨sub g,de⟩
    exact False.elim ((by decide : ¬ 13 ≤ 12) (de ▸ ge x))
  have e : Family E :=
    ⟨insert_far _ fe _ df,by unfold E; rw [insert_rank _ _ (outside df),EvenPart,
      finrank_span_low_nozero C c nz],⟨i,gap_low a same⟩⟩
  refine ⟨E,e,same,Submodule.eq_of_le_of_finrank_eq ?_
    ((opt e (gap_low a same)).2.trans v.2.symm)⟩
  have k : ∀ x ∈ EvenPart C, clear i x ∈ V := by
    intro x hx
    rw [clear_at ((span_low_at C c i a x).mp hx).2]
    exact l (le_extension _ hx)
  apply sup_le
  · rintro _ ⟨u,h,rfl⟩
    rcases insert_dichotomy (U := EvenPart C) h with g|⟨x,rfl⟩
    · exact k _ g
    rw [map_add,clear_raise z]
    exact V.add_mem (k _ x.property) b
  apply Submodule.span_le.mpr
  intro w hw
  rw [Set.mem_singleton_iff.mp hw]
  exact v.one

abbrev Codes (C : Space 32) := {E : Space 32 // Family E ∧ low C = low E}
abbrev Parents (C : Space 32) :=
  {V : Space 32 // far V ∧ Module.finrank B V = 11 ∧ closure C ≤ V}

def toParent (_c : Family C) (a : uncovered C i) (x : Codes C) : Parents C :=
  let b := gap_low a x.property.2
  let o := opt x.property.1 b
  ⟨lift x.val i,o.1,o.2,by rw [closure_eq x.property.2];exact closure_le x.property.1 b⟩

theorem toParent_bijective (c : Family C) (a : uncovered C i) :
    Function.Bijective (toParent c a) := by
  constructor
  · rintro ⟨E,e,h⟩ ⟨U,u,k⟩ r
    have q : lift E i = lift U i := congrArg Subtype.val r
    have g : Carries (lift E i) (lift U i) 1 := by rw [q];exact fun _ => Iff.rfl
    have f : Carries (closure E) (closure U) 1 := by
      rw [closure_eq (h.symm.trans k)]
      exact fun _ => Iff.rfl
    exact Subtype.ext (Submodule.ext (recover e (gap_low a h) u (gap_low a k) g f rfl))
  rintro ⟨V,f,r,l⟩
  obtain ⟨E,e,h,t⟩ := realize c a ⟨f,r⟩ l
  exact ⟨⟨E,e,h⟩,Subtype.ext t⟩

def copies (C : Space 32) := Nat.card (Codes C)

theorem copies_eq (c : Family C) : copies C = Hyper32.parentCount (closure C) := by
  obtain ⟨i,hi⟩ := c.2.2
  exact Nat.card_congr (Equiv.ofBijective _ (toParent_bijective c hi))

end
end ThreeWeight.General.Rebuild32
