module
public import Mark32Triple

/-! The two projective weight distributions are separated by a dual
triple. The test still makes sense on the full unlabelled code. -/
@[expose] public section
namespace ThreeWeight.General.Bisect32
open Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem incident (e : Bool) (i : Tag) : Triple (model e i) ↔
    paired i = true ∧ i ≠ 3 := by
  have val := valid (e,i)
  have c : Family (model e i) := val
  have u := uncovered_of_parity (model_parity e i)
  have h := (base_spec e).1
  have k := (base_spec e).2
  have pair (a b : Fin 32) (na : a ≠ 0) (nb : b ≠ 0) :
      (∀ w ∈ model e i, w 0 = w a + w b) ↔
      index e i = coordinate (Mark32.base e) a + coordinate (Mark32.base e) b := by
    rw [model_eq]
    constructor
    · intro hp
      apply LinearMap.ext
      intro x
      have q := hp _ (attach_mem _ (index e i) x)
      rw [attach_zero,attach_other _ _ na,attach_other _ _ nb] at q
      exact q
    · rintro q _ ⟨x,rfl⟩
      rw [attach_zero,attach_other _ _ na,attach_other _ _ nb,q]
      rfl
  rw [pair_test c u,← index_double]
  constructor
  · rintro ⟨p,hp,_⟩
    obtain ⟨lt,na,nb,x⟩ := hp
    have q := (pair _ _ na nb).mp x
    refine ⟨⟨p.1,p.2,lt,q⟩,?_⟩
    intro g
    have ne : i ≠ 0 := by rw [g]; decide
    obtain ⟨j,hj⟩ := (index_single e i ne).mpr g
    have z : coordinate (Mark32.base e) 0 = 0 := LinearMap.ext (base_zero e)
    have jn : j ≠ 0 := by
      intro g0
      rw [g0,z] at hj
      exact ne ((bit_zero e i).mp hj)
    have t : index e i = coordinate (Mark32.base e) 0 + coordinate (Mark32.base e) j := by
      rw [z,zero_add,hj]
    rcases pair_unique ((length32_pair_criterion _ h).mp k) _ lt q 0 j t jn.symm with r|r
    · exact na r.1.symm
    · exact nb r.1.symm
  · rintro ⟨⟨a,b,ab,q⟩,ne⟩
    have na : a ≠ 0 := by
      intro s
      rw [s, show coordinate (Mark32.base e) 0 = 0 from LinearMap.ext (base_zero e), zero_add] at q
      have ni : i ≠ 0 := by
        intro g
        have w := (index_double e i).mp ⟨a,b,ab,by
          rwa [s,show coordinate (Mark32.base e) 0 = 0 from LinearMap.ext (base_zero e), zero_add]⟩
        rw [g] at w
        exact (by decide : paired 0 ≠ true) w
      exact ne ((index_single e i ni).mp ⟨b,q⟩)
    have nb : b ≠ 0 := by omega
    have r : PairAt (model e i) 0 (a,b) := ⟨ab,na,nb,(pair a b na nb).mpr q⟩
    exact ⟨_,r,fun p v => pair_unique_at c u _ _ v r⟩

theorem triple_shape (j : Idx) (C : Space 32) (g : Equivalent C (rep j)) :
    Triple C ↔ j.2 = 5 ∨ j.2 = 7 ∨ j.2 = 8 := by
  rw [show Triple C ↔ Triple (rep j) from ⟨triple_pull g.symm,triple_pull g⟩,Mark32.rep,incident]
  exact (by decide +kernel : ∀ i : Tag, (paired i = true ∧ i ≠ 3) ↔ i=5 ∨ i=7 ∨ i=8) j.2

theorem triple_mass :
    Nat.card {C : Space 32 // Family C ∧ Triple C} * 155 = 930 * Nat.factorial 32 ∧
    Nat.card {C : Space 32 // Family C ∧ Projective C ∧ ¬Triple C} * 155 =
      1054 * Nat.factorial 32 := by
  have a := Mark32.mass Triple (fun i => decide (i=5 ∨ i=7 ∨ i=8))
    (fun j C h => (triple_shape j C h).trans decide_eq_true_iff.symm)
  have b := Mark32.mass (fun C => Projective C ∧ ¬Triple C)
    (fun i => decide ((i ≠ 0 ∧ i ≠ 3) ∧ ¬(i=5 ∨ i=7 ∨ i=8)))
    (fun j C h => by rw [(kind j C h).2.2,triple_shape j C h,decide_eq_true_iff])
  refine ⟨a.trans ?_,b.trans ?_⟩ <;> congr 1

end
end ThreeWeight.General.Bisect32
