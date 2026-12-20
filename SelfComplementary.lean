module

public import Maximum
import all AdjoinOnes
import Mathlib.Tactic.Ring

/-! The corresponding sharp result after adjoining the all-one word. -/
@[expose] public section
namespace ThreeWeight
open Finset Submodule
open scoped Classical

/-- Doubly even, self-complementary, minimum distance at least 20,
with an automorphism of cycle type 3^16. -/
def SelfComplementaryCubic (C : Code) : Prop :=
  (1 : Word) ∈ C ∧ (∀ x ∈ C, x ≠ 0 → 20 ≤ weight x ∧ 4 ∣ weight x) ∧
    ∃ p : Equiv.Perm Position, Preserves C p ∧ (∀ i, p (p (p i)) = i) ∧ (∀ i, p i ≠ i)

private abbrev ones := span (ZMod 2) ({1} : Set Word)

private theorem dim_add_one (C : Code) (h : (1 : Word) ∉ C) :
    Module.finrank (ZMod 2) ↥(C ⊔ ones) = Module.finrank (ZMod 2) C + 1 := by
  have nz : (1 : Word) ≠ 0 := by
    intro e
    exact one_ne_zero (show (1 : ZMod 2) = 0 from congrFun e 0)
  have d : Disjoint C ones := disjoint_span_singleton_of_notMem h
  have t := C.finrank_sup_add_finrank_inf_eq ones
  rw [d.eq_bot, finrank_bot, add_zero] at t
  simpa [ones,finrank_span_singleton nz] using t

private theorem comp (x : Word) : weight x + weight (x+1) = 48 :=
  AdjoinOnes.complement x

private theorem cancel (x : Word) : x+1+1 = x := by
  rw [add_assoc,show (1:Word)+1 = 0 from funext fun _ =>
    (by decide : (1:ZMod 2) + 1 = 0), add_zero]

/-- The parity of one cycle is an invariant linear functional taking
value one on the all-one word. Its kernel can have zero coordinates. -/
theorem self_complementary_bound (C : Code) (h : SelfComplementaryCubic C) :
    Module.finrank (ZMod 2) C ≤ 9 := by
  obtain ⟨one,hw,p,hp,cube,free⟩ := h
  let l : Word →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => x 0 + x (p 0) + x (p (p 0))
      map_add' := by intros; simp only [Pi.add_apply]; ac_rfl
      map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, smul_add] }
  have l1 : l 1 = 1 := by change (1:ZMod 2) + 1 + 1 = 1; decide
  let K := C ⊓ LinearMap.ker l
  have outside : (1 : Word) ∉ K := fun t => one_ne_zero (l1.symm.trans t.2)
  have e : K ⊔ ones = C := by
    apply le_antisymm
    · exact sup_le inf_le_left (span_le.mpr (Set.singleton_subset_iff.mpr one))
    intro x hx
    have bin : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases bin (l x) with t|t
    · exact (show K ≤ K ⊔ ones from le_sup_left) (show x ∈ K from ⟨hx,t⟩)
    have y : x+1 ∈ K := by
      refine ⟨C.add_mem hx one, LinearMap.mem_ker.mpr ?_⟩
      rw [map_add,t,l1]; decide
    exact Submodule.mem_sup.mpr ⟨_, y, 1, subset_span (Set.mem_singleton _), cancel x⟩
  have kw : AllowedWeights K := by
    intro x hx
    have nz : x.val ≠ 0 := fun e => hx (Subtype.ext e)
    have nz' : x.val + 1 ≠ 0 := by
      intro t
      have e' := cancel x.val
      rw [t,zero_add] at e'
      exact outside (e'.symm ▸ x.property)
    obtain ⟨lo,dv⟩ := hw _ x.property.1 nz
    have hi := (hw _ (C.add_mem x.property.1 one) nz').1
    have := comp x.val
    omega
  have keep : Preserves K p := by
    intro x
    refine ⟨hp ⟨x.val,x.property.1⟩, LinearMap.mem_ker.mpr ?_⟩
    change x.val (p 0) + x.val (p (p 0)) + x.val (p (p (p 0))) = 0
    rw [cube]
    have k : x.val 0 + x.val (p 0) + x.val (p (p 0)) = 0 := x.property.2
    exact (add_rotate _ _ _).symm.trans k
  have b : Module.finrank (ZMod 2) K ≤ 8 := by
    have bound := dimension_le_nine K kw
    by_contra! big
    exact three_cycles_excluded K (by omega) kw p keep cube free
  have d := dim_add_one K outside
  rw [e] at d
  omega

private theorem attain_nine :
    ∃ C : Code, SelfComplementaryCubic C ∧ Module.finrank (ZMod 2) C = 9 := by
  obtain ⟨C,p,dim,_,hw,hp,cube,free⟩ := Example8.example_exists
  have outside : (1 : Word) ∉ C := by
    intro h
    have nz : (⟨1,h⟩ : C) ≠ 0 := by
      intro eq
      exact one_ne_zero (show (1:ZMod 2) = 0 from congrFun (congrArg Subtype.val eq) 0)
    have t := hw _ nz
    simp [weight] at t
  have d := dim_add_one C outside
  rw [dim] at d
  refine ⟨C ⊔ ones, ⟨?_, ?_, p, ?_, cube,free⟩,d⟩
  · exact (show ones ≤ C ⊔ ones from le_sup_right) (subset_span (Set.mem_singleton _))
  · intro x hx nz
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hz
    have w : weight y = 0 ∨ weight y = 20 ∨ weight y = 24 ∨ weight y = 28 := by
      by_cases h : y = 0
      · subst y; simp [weight]
      exact .inr (hw ⟨y,hy⟩ (fun e => h (congrArg Subtype.val e)))
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b with rfl|rfl
    · simp only [zero_smul,add_zero] at nz ⊢
      have h := hw ⟨y,hy⟩ (fun e => nz (congrArg Subtype.val e))
      change weight y = 20 ∨ weight y = 24 ∨ weight y = 28 at h
      omega
    · rw [one_smul]
      have := comp y
      omega
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hz
    exact Submodule.mem_sup.mpr ⟨_,hp ⟨y,hy⟩,_,mem_span_singleton.mpr ⟨b,rfl⟩,rfl⟩

theorem self_complementary_maximum_nine :
    IsGreatest {k : ℕ | ∃ C : Code, SelfComplementaryCubic C ∧
      Module.finrank (ZMod 2) C = k} 9 := by
  refine ⟨attain_nine, ?_⟩
  rintro _ ⟨C,h,rfl⟩
  exact self_complementary_bound C h

end ThreeWeight
