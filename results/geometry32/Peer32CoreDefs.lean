module
public import Peer32Linear
public import Peer32Action

/-! The intrinsic core of a code and transport by coordinate permutations. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Sep32 Group32 Sharp32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192


/-- The words on which every automorphism squaring to the identity acts
by either identity or complementation. -/
def Core (D : Space 32) : Set W :=
  {w | w ∈ D ∧ ∀ p ∈ isometries D, p*p = 1 →
    (fun i => w (p i)) = w ∨ (fun i => w (p i)) = w + ones}

/-- The affine Boolean functions in the standard binary labelling of the positions. -/
def flat : Set W := {w | ∀ x y : Fin 32, w (x ^^^ y) = w x + w y + w 0}

variable {D E : Space 32} {p : P}

private theorem transport (h : Carries D E p) {w : W} (hw : w ∈ Core D) :
    (fun i => w (p i)) ∈ Core E := by
  refine ⟨(h w).mp hw.1,?_⟩
  intro q hq hq2
  have hp : p * q * p⁻¹ ∈ isometries D := (h.trans hq).trans h.symm
  have sq : p * q * p⁻¹ * (p * q * p⁻¹) = 1 := by
    rw [mul_assoc,← mul_assoc p⁻¹,← mul_assoc p⁻¹,inv_mul_cancel,one_mul,
      ← mul_assoc, mul_assoc p q, hq2,mul_one,mul_inv_cancel]
  have eq (i : I) : (p * q * p⁻¹) (p i) = p (q i) := by
    change p (q (p.symm (p i))) = _
    rw [p.symm_apply_apply]
  rcases hw.2 _ hp sq with hu|hu
  · left
    exact funext fun i => (congrArg w (eq i).symm).trans (congrFun hu (p i))
  · right
    exact funext fun i => (congrArg w (eq i).symm).trans (congrFun hu (p i))

theorem core_move (h : Carries D E p) (w : W) :
    w ∈ Core D ↔ (fun i => w (p i)) ∈ Core E := by
  refine ⟨transport h, fun hw => ?_⟩
  have hh : (fun i => w (p (p.symm i))) ∈ Core D := transport h.symm hw
  simpa only [Equiv.apply_symm_apply] using hh

end
end ThreeWeight.General.Peer32
