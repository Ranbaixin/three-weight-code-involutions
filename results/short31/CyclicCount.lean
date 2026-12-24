module
public import Orderings31
public import Distance31
import Mathlib.Tactic.Group

/-! Number of distinct cyclic subspaces with respect to one fixed
coordinate shift, both per equivalence class and in total. -/
@[expose] public section
namespace ThreeWeight.General.CyclicMass
open Pad31 Distance31
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem rotation_iff {C D : Space 31} {p : P} (h : Carries31 C D p) :
    Cyclic31 D ↔ rotate p ∈ isometries31 C := by
  constructor
  · intro t
    have s : Carries31 D D shift := t
    exact (h.trans s).trans h.symm
  · intro t
    have s : Carries31 C C (rotate p) := t
    have u := (h.symm.trans s).trans h
    have e : p⁻¹ * rotate p * p = shift := by unfold rotate; group
    rw [e] at u
    exact u

theorem per_class (C : Space 31) (hd : far C) (hk : Module.finrank (ZMod 2) C = 10) :
    Nat.card {D : Space 31 // Equivalent31 C D ∧ Cyclic31 D} = 6 := by
  let T := {D : Space 31 // Equivalent31 C D ∧ Cyclic31 D}
  let G := isometries31 C
  let U := {p : P // rotate p ∈ G}
  have size : Nat.card G = 155 := automorphisms C (Base31.forced C hd hk) hk
  have nu : Nat.card U = 930 := ordering_count G size
  let g (A : T) : P := Classical.choose A.property.1
  have hg (A : T) : Carries31 C A.val (g A) := Classical.choose_spec A.property.1
  have hg' (A : T) (q : G) : Carries31 C A.val (q.val * g A) :=
    Carries31.trans q.property (hg A)
  let f : T × G → U := fun x =>
    ⟨x.2.val * g x.1,(rotation_iff (hg' x.1 x.2)).mp x.1.property.2⟩
  have inj : Function.Injective f := by
    rintro ⟨X,i⟩ ⟨Y,j⟩ eq
    have e : i.val * g X = j.val * g Y := congrArg (fun u : U => u.val) eq
    have t := hg' X i
    rw [e] at t
    have hxy : X = Y := Subtype.ext (t.unique_target (hg' Y j))
    subst Y
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel e))
  have sur : Function.Surjective f := by
    rintro ⟨p,hp⟩
    let E := C.map (pull31 p).toLinearMap
    have he : Carries31 C E p := carries_map C p
    let X : T := ⟨E,⟨p,he⟩,(rotation_iff he).mpr hp⟩
    let a : G := ⟨p * (g X)⁻¹, he.trans (hg X).symm⟩
    refine ⟨(X,a),Subtype.ext ?_⟩
    change p * (g X)⁻¹ * g X = p
    rw [mul_assoc,inv_mul_cancel,mul_one]
  have e := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Nat.card_prod,nu,size] at e
  change Nat.card T = 6
  omega

theorem all_cyclic :
    Nat.card {C : Space 31 // far C ∧ Module.finrank (ZMod 2) C = 10 ∧ Cyclic31 C} = 12 := by
  obtain ⟨R,spec,sep,cover⟩ := Distance31.optimal.2
  let T := {C : Space 31 // far C ∧ Module.finrank (ZMod 2) C = 10 ∧ Cyclic31 C}
  let F (i : Fin 2) := {C : Space 31 // Equivalent31 (R i) C ∧ Cyclic31 C}
  have card (i : Fin 2) : Nat.card (F i) = 6 := per_class _ (spec i).1 (spec i).2.1
  let b (i : Fin 2) : Fin 6 ≃ F i := by
    let : Finite (F i) := Nat.finite_of_card_ne_zero (by rw [card]; decide)
    let : Fintype (F i) := Fintype.ofFinite _
    exact (Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card).symm.trans (card i))).symm
  have mem (i : Fin 2) (A : F i) : far A.val ∧
      Module.finrank (ZMod 2) A.val = 10 ∧ Cyclic31 A.val := by
    have h := Base31.forced _ (spec i).1 (spec i).2.1
    exact ⟨allowed_far (A.property.1.allowed h),A.property.1.finrank.symm.trans
      (spec i).2.1,A.property.2⟩
  let f : Fin 2 × Fin 6 → T := fun x => ⟨(b x.1 x.2).val,mem x.1 (b x.1 x.2)⟩
  have inj : Function.Injective f := by
    rintro ⟨i,k⟩ ⟨j,l⟩ e
    have q : (b i k).val = (b j l).val := congrArg (fun t : T => t.val) e
    have h := (b i k).property.1
    rw [q] at h
    have t := sep i j (h.trans (b j l).property.1.symm)
    subst j
    exact Prod.ext rfl ((b i).injective (Subtype.ext q))
  have sur : Function.Surjective f := by
    rintro ⟨C,h,k,t⟩
    obtain ⟨i,hi,_⟩ := cover C h k
    let A : F i := ⟨C,hi.symm,t⟩
    refine ⟨(i,(b i).symm A),Subtype.ext ?_⟩
    change (b i ((b i).symm A)).val = C
    rw [Equiv.apply_symm_apply]
  change Nat.card T = 12
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Nat.card_prod,Nat.card_fin,Nat.card_fin]

end
end ThreeWeight.General.CyclicMass
