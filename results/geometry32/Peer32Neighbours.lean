module
public import Peer32MetricPath
public import Peer32MetricFast

/-! Every cross-class neighbour is reached by one of the 31 rotations. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def side (s : Bool) : Space 32 := if s then D5 else D3

def link (s : Bool) : P := if s then matchPerm⁻¹ else matchPerm

def visit (s : Bool) (p : P) := acted (side s) p

def advance (s : Bool) (p : P) (a : X) := link s * (h a 0 * p)

theorem side_group (s : Bool) : isometries (side s) = isometries D3 := by
  cases s
  · rfl
  · exact (common_group card3 card5).symm

theorem side_opt (s : Bool) : Optimal (side s) := by
  cases s
  · exact opt3
  · exact opt5

theorem edge (s : Bool) (p : P) (a : X) :
    Across (visit s p) (visit (!s) (advance s p a)) := by
  cases s
  · exact edge35 p a 0
  · exact edge53 p a

private def index : I → X :=
  ![0,0,1,18,2,5,19,11,3,29,6,27,20,8,12,23,4,10,30,17,7,22,28,26,21,25,9,16,13,14,24,15]

private def test (s : Bool) (a : X) (x : I) : I :=
  get (if s then ntab else mtab) (fast a 0 (get (if s then mtab else ntab) x))

private theorem test_ok (s : Bool) (a : X) (x : I) :
    test s a x = (link s * h a 0 * (link s)⁻¹) x := by
  cases s <;>
    simp [test,fast_correct,link,forward_correct,backward_correct]

theorem no_rotation (s : Bool) (a : X) (u : X) (v : Y)
    (e : link s * h a 0 * (link s)⁻¹ = h u v) : a = 0 := by
  have eq (x : I) : test s a x = fast u v x := by rw [test_ok,fast_correct,e]
  have k : ∀ i : X, ∀ j : Y, index (fast i j 1) = i := by decide +kernel
  have chk : ∀ t : Bool, ∀ d : X, ∀ j : Y,
      test t d 2 = fast (index (test t d 1)) j 2 →
      test t d 4 = fast (index (test t d 1)) j 4 → d = 0 := by decide +kernel
  apply chk s a v
  · rw [eq 1,k]; exact eq 2
  · rw [eq 1,k]; exact eq 4

theorem advance_inj (s : Bool) (p : P) {a b : X}
    (e : visit (!s) (advance s p a) = visit (!s) (advance s p b)) : a = b := by
  have image := act (side (!s)) (advance s p a)
  unfold visit at e
  rw [e] at image
  have v : advance s p a * (advance s p b)⁻¹ ∈ isometries (side (!s)) :=
    image.trans (act _ _).symm
  have eq : advance s p a * (advance s p b)⁻¹ = link s * h (a-b) 0 * (link s)⁻¹ := by
    unfold advance
    rw [← mul_assoc,← mul_assoc (link s) (h b 0),mul_inv_rev,mul_assoc,
      ← mul_assoc p,mul_inv_cancel,one_mul,mul_inv_rev,← mul_assoc,mul_assoc (link s) _ (h b 0)⁻¹,
      h_inv,h_mul,neg_zero,add_zero,show doublePower 0 = 1 from rfl,one_mul,one_mul,sub_eq_add_neg]
  rw [eq,side_group] at v
  have z : (link s * h (a-b) 0 * (link s)⁻¹) 0 = 0 := by
    rw [← test_ok]
    exact (by decide +kernel : ∀ t : Bool, ∀ b : X, test t b 0 = 0) _ _
  obtain ⟨x,y,k⟩ := h_exhaust _ v z
  exact sub_eq_zero.mp (no_rotation _ _ _ _ k)

theorem neighbours {s : Bool} {p : P} {E : Space 32} (e : Across (visit s p) E) :
    ∃ a : X, E = visit (!s) (advance s p a) := by
  let T := {D : Space 32 // Across (visit s p) D}
  let f : X → T := fun a => ⟨_,edge s p a⟩
  have inj : Function.Injective f := fun _ _ k => advance_inj s p (congrArg Subtype.val k)
  let : Finite (Space 32) := Hyper32.finite_spaces
  have d : Optimal (visit s p) := (side_opt s).transfer (same (act _ _))
  have mass : Nat.card T ≤ Nat.card X := by
    rw [Nat.card_fin]
    exact (degrees _ d.1 d.2).2.1.le
  obtain ⟨a,v⟩ := (inj.bijective_of_nat_card_le mass).2 ⟨E,e⟩
  exact ⟨a,(congrArg Subtype.val v).symm⟩

theorem neighbours35 {p : P} {E : Space 32} (e : Across (acted D3 p) E) :
    ∃ a : X, E = acted D5 (step35 p a 0) :=
  neighbours (s:=false) (p:=p) e

theorem neighbours53 {p : P} {E : Space 32} (e : Across (acted D5 p) E) :
    ∃ a : X, E = acted D3 (step53 p a) :=
  neighbours (s:=true) (p:=p) e

end
end ThreeWeight.General.Peer32.Metric
