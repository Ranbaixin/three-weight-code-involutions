module
public import Pad31Orders
import Mathlib.Algebra.Group.Equiv.Defs

/-! Appending a zero coordinate preserves the actual automorphism group
when the original code has full support. -/
@[expose] public section
namespace ThreeWeight.General.Pad31
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem lift_one : liftPerm 1 = 1 := by
  apply Equiv.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact lift_last _
  · exact lift_cast _ _

theorem lift_mul (p q : Equiv.Perm (Fin 31)) :
    liftPerm (p*q) = liftPerm p * liftPerm q := by
  apply Equiv.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Equiv.Perm.mul_apply,lift_last,lift_last,lift_last]
  · rw [Equiv.Perm.mul_apply,lift_cast,lift_cast,lift_cast,Equiv.Perm.mul_apply]

def liftHom (C : Space 31) : isometries31 C →* Sep32.isometries (pad C) where
  toFun p := ⟨liftPerm p.val,(lift_iff C C p.val).mpr p.property⟩
  map_one' := Subtype.ext lift_one
  map_mul' p q := Subtype.ext (lift_mul p.val q.val)

theorem liftHom_bijective (C : Space 31) (hu : ∀ i : Fin 31, ∃ x : C, x.val i ≠ 0) :
    Function.Bijective (liftHom C) := by
  let : Fintype (isometries31 C) := Fintype.ofFinite _
  let : Fintype (Sep32.isometries (pad C)) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro p q h
    exact Subtype.ext (lift_injective (congrArg Subtype.val h))
  · rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact automorphisms_pad C hu

/-- The isomorphism sends a permutation to its extension fixing the new point. -/
def liftIso (C : Space 31) (hu : ∀ i : Fin 31, ∃ x : C, x.val i ≠ 0) :
    isometries31 C ≃* Sep32.isometries (pad C) :=
  MulEquiv.ofBijective (liftHom C) (liftHom_bijective C hu)

theorem automorphism_isomorphism (C : Space 31) (hc : Allowed31 C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    ∃ e : isometries31 C ≃* Sep32.isometries (pad C),
      ∀ p : isometries31 C, (e p).val = liftPerm p.val :=
  ⟨liftIso C (full_support C hc hk),fun _ => rfl⟩

end
end ThreeWeight.General.Pad31
