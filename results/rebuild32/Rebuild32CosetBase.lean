module
public import Rebuild32Fibre
public import Mark32Radius

/-! The span of the minimum words is the entire even part. If it has
codimension one, its translates of minimum weight at least thirteen
are precisely the new halves of the codes with these minimum words. -/

@[expose] public section
namespace ThreeWeight.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32 Mass32 Deep32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {C E : Space 32} {y : W}

theorem coset_le (h : low C = low E) : EvenPart C ≤ E := by
  rw [EvenPart,h]
  exact Submodule.span_le.mpr fun _ hw => hw.1

theorem coset_out (hy : y ∉ EvenPart C) (x : EvenPart C) :
    x.val + y ∉ EvenPart C := by
  intro k
  have v := (EvenPart C).add_mem x.property k
  rw [← add_assoc,Class32.cancelFun,zero_add] at v
  exact hy v

theorem coset_insert_mem (C : Space 32) (y : W) :
    y ∈ insertWord (EvenPart C) y :=
  (show Submodule.span B {y} ≤ insertWord (EvenPart C) y from le_sup_right)
    (Submodule.mem_span_singleton_self _)

theorem coset_insert_eq (c : Family C) (n : ¬ ZeroCol C)
    (e : Family E) (h : low C = low E) (m : y ∈ E) (o : y ∉ EvenPart C) :
    insertWord (EvenPart C) y = E := by
  apply Submodule.eq_of_le_of_finrank_eq
  · refine sup_le (coset_le h) (Submodule.span_le.mpr ?_)
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact m
  · rw [insert_rank _ _ o,EvenPart,finrank_span_low_nozero _ c n,e.2.1]

theorem coset_ge (e : Family E) (h : low C = low E)
    (m : y ∈ E) (o : y ∉ EvenPart C) : 13 ≤ distance (EvenPart C) y := by
  apply (dist_ge _ _ _).mpr
  intro x
  have b := (dist_ge _ _ _).mp (far_of_parent (coset_le h) e.1 y m o) x
  by_contra! k
  have w : x.val + y ∈ low E := ⟨E.add_mem (coset_le h x.property) m,by omega⟩
  rw [← h] at w
  exact coset_out o x (Submodule.subset_span w)

theorem coset_iff (c : Family C) (n : ¬ ZeroCol C) (y : W) :
    13 ≤ distance (EvenPart C) y ↔
      Family (insertWord (EvenPart C) y) ∧
      low C = low (insertWord (EvenPart C) y) ∧ y ∉ EvenPart C := by
  refine ⟨fun d => ?_,fun ⟨e,h,o⟩ => coset_ge e h (coset_insert_mem _ _) o⟩
  have b : 12 ≤ distance (EvenPart C) y := Nat.le_trans (by decide : 12 ≤ 13) d
  have f : far (EvenPart C) := by
    intro x nx
    apply c.1 ⟨x.val,(coset_le (C := C) rfl) x.property⟩
    exact fun h => nx (Subtype.ext (congrArg (fun z : C => z.val) h))
  have same : low C = low (insertWord (EvenPart C) y) := by
    ext w
    refine ⟨fun a => ⟨(show EvenPart C ≤ insertWord (EvenPart C) y from le_sup_left)
      (Submodule.subset_span a),a.2⟩,?_⟩
    rintro ⟨a,t⟩
    rcases insert_dichotomy (U := EvenPart C) a with g|⟨x,rfl⟩
    · exact ⟨(coset_le (C := C) rfl) g,t⟩
    have k := (dist_ge _ _ _).mp d x
    omega
  obtain ⟨i,hi⟩ := c.2.2
  exact ⟨⟨insert_far _ f _ b,by rw [insert_rank _ _ (outside b),EvenPart,
    finrank_span_low_nozero _ c n],i,gap_low hi same⟩,same,outside b⟩

end
end ThreeWeight.General.Rebuild32
