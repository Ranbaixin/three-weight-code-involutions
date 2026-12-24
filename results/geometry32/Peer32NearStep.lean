module
public import Peer32NearSegment

/-! Verify all outgoing edges of one orbit by using its representative and 31 rotations. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Layer
open Metric
open Sep32 Sharp32 Hyper32
open Group32 (I)
open scoped Fin.CommRing
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- A 32-bit certificate consists of two semilinear adjustments and
the destination index. The four exponents occur in the low twenty bits. -/
def leftScale (j : ℕ) : X := ⟨(j &&& 31)%31,Nat.mod_lt _ (by decide)⟩
def leftFrob (j : ℕ) : Y := ⟨((j >>> 5) &&& 31)%5,Nat.mod_lt _ (by decide)⟩
def rightScale (j : ℕ) : X := leftScale (j >>> 10)
def rightFrob (j : ℕ) : Y := leftFrob (j >>> 10)
def index (j : ℕ) := j >>> 20

def targetValue (s : Bool) (k : ℕ) (r : X) (j : ℕ) (z : I) :=
  let seed := fast (rightScale j) (rightFrob j) z
  let step := fastLink s (fast r 0 (model k seed))
  fast (leftScale j) (leftFrob j) step

def Correct (n k : ℕ) (r : X) (j t m : ℕ) : Prop :=
  index j < m ∧ ∀ i : Y, targetValue (phy n) k r j (columns i) =
    model (cell t (index j)) (columns i)

instance (n k : ℕ) (r : X) (j t m : ℕ) : Decidable (Correct n k r j t m) := by
  unfold Correct
  infer_instance

variable {a b t m u n k j : ℕ} {r : X}

theorem transition (v : Valid n k) (w : Valid (n+1) (cell t (index j)))
    (e : Correct n k r j t m) :
    h (leftScale j) (leftFrob j) * advance (phy n) (lift n k) r *
      h (rightScale j) (rightFrob j) = lift (n+1) (cell t (index j)) := by
  have g := same_basis (((lin_h (leftScale j) (leftFrob j)).mul
      (lin_next (phy n) (lin_lift n k) r)).mul (lin_h (rightScale j) (rightFrob j))).xor
    (lin_lift (n+1) (cell t (index j))).xor
    (by
      intro i
      simpa only [targetValue,fast_correct,v.eval,eq_fastLink,w.eval,
        Equiv.Perm.mul_apply,advance] using e.2 i)
  exact Equiv.Perm.ext (congrFun g)

theorem landed (v : Valid n k) (seg : Area (n+1) t 0 m a b u)
    (e : Correct n k r j t m) (x : X) (i : Y) :
    Covered (n+1) t m (visit (!(phy n)) (advance (phy n) (lift n k * h x i) r)) := by
  let l := h (leftScale j) (leftFrob j)
  let q := h (rightScale j) (rightFrob j)
  have step : l * advance (phy n) (lift n k) r * q = lift (n+1) (cell t (index j)) :=
    transition v (seg.1 _ (Nat.zero_le _) e.1).1 e
  have part : ∃ c d, h c d = q⁻¹ * h x i := by
    unfold q
    rw [h_inv,h_mul]
    exact ⟨_,_,rfl⟩
  obtain ⟨c,d,cd⟩ := part
  refine ⟨index j,Nat.zero_le _,e.1,member.mpr ⟨c,d,?_⟩⟩
  rw [point,← step,cd,← mul_assoc _ q⁻¹,mul_inv_cancel_right,mul_assoc,lift_drop]
  rw [phy,advance,advance,mul_assoc,mul_assoc]

def cert (line : ℕ) (a : X) := (line >>> (32*a.val)) &&& 0xffffffff

def ClosedRow (n k t m line : ℕ) := ∀ r : X, Correct n k r (cert line r) t m

instance (n k t m line : ℕ) : Decidable (ClosedRow n k t m line) := by
  unfold ClosedRow
  infer_instance

theorem full_step {E D : Space 32} {line : ℕ} (v : Valid n k)
    (seg : Area (n+1) t 0 m a b u) (c : ClosedRow n k t m line)
    (f : E ∈ image n k) (g : Across E D) :
    Covered (n+1) t m D := by
  obtain ⟨x,i,rfl⟩ := member.mp f
  obtain ⟨d,rfl⟩ := neighbours g
  exact landed v seg (c d) x i

end
end ThreeWeight.General.Peer32.Layer
