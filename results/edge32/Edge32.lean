module
public import Edge32Hit3
public import Edge32Hit5

/-! Equal four-position counts and identical full weight distributions do not
classify arbitrary projective length-32 distance-twelve codes of dimension ten.
In these two examples the covering radius is eleven. -/
@[expose] public section
namespace ThreeWeight.General.Edge32
open Sep32 Sharp32 Sharp32.Orbit32 Mass32 Deep32 Hyper32
open Hit32 (transversals)
open scoped Classical
noncomputable section

theorem distinct : ¬ Equivalent Y3.C Y5.C :=
  separate Y3.full Y3.parity_zero Y5.parity_zero

theorem same_counts (t : ℕ) : countAt Y3.C t = countAt Y5.C t :=
  (Y3.profile.2.2 t).trans (Y5.profile.2.2 t).symm

theorem parity_positions :
    (∃! i : Fin 32, parityAt Y3.C i) ∧ (∃! i : Fin 32, parityAt Y5.C i) :=
  ⟨⟨0,Y3.parity_zero,fun _ h => parity_unique _ Y3.full h Y3.parity_zero⟩,
   ⟨0,Y5.parity_zero,fun _ h => parity_unique _ Y5.full h Y5.parity_zero⟩⟩

/-- Every proper same-length supercode violates the minimum-distance condition. -/
theorem maximal_of_spectrum {C : Space 32} (hd : far C)
    (hk : Module.finrank B C = 10) (s : Spectrum C) :
    ∀ D : Space 32, far D → C ≤ D → D = C := by
  intro D good sub
  apply le_antisymm _ sub
  intro y hy
  by_contra out
  have h := far_of_parent sub good y hy out
  obtain ⟨E,e,k,le,_⟩ := (far_iff_extension C hd hk y).mp h
  exact not_liftable s ⟨E,e,k,le⟩

theorem maximal :
    (∀ D : Space 32, far D → Y3.C ≤ D → D = Y3.C) ∧
    (∀ D : Space 32, far D → Y5.C ≤ D → D = Y5.C) :=
  ⟨maximal_of_spectrum Y3.profile.1 Y3.profile.2.1 Y3.profile.2.2,
   maximal_of_spectrum Y5.profile.1 Y5.profile.2.1 Y5.profile.2.2⟩

theorem collision :
    ∃ C E : Space 32,
      Example C ∧ Example E ∧
      (∀ t : ℕ, countAt C t = countAt E t) ∧
      transversals C = 10085 ∧ transversals E = 10085 ∧
      ¬ Equivalent C E :=
  ⟨Y3.C,Y5.C,Y3.example_proof,Y5.example_proof,same_counts,
    Y3.hits_four,Y5.hits_four,distinct⟩

/-- Sharp bound on the nonextendible subfamily, attained by both witnesses. -/
theorem sharp :
    (∀ C : Space 32, far C → Module.finrank B C = 10 → ¬ Liftable C →
      ∀ y : W, ∃ x : C, wt (x.val + y) ≤ 11) ∧
    ∃ C E : Space 32, Example C ∧ Example E ∧ ¬ Equivalent C E := by
  refine ⟨?_,Y3.C,Y5.C,Y3.example_proof,Y5.example_proof,distinct⟩
  intro C h k outside y
  obtain ⟨x,hx⟩ := nearest C y
  have b := bound C h k y
  have ne : distance C y ≠ 12 :=
    fun e => outside ((radius_iff_extension C h k).mp ⟨y,e⟩)
  exact ⟨x,by omega⟩

end
end ThreeWeight.General.Edge32
