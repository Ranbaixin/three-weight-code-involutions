module
public import Peer32MetricH

/-! Words of length five joining an exponent-three parent to an exponent-five parent. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def Five (E : Space 32) : Prop :=
  ∃ U V W X : Space 32, Across D3 U ∧ Across U V ∧ Across V W ∧ Across W X ∧ Across X E

def step35 (p : P) (a : X) (i : Y) := matchPerm * (h a i * p)
def step53 (p : P) (a : X) := matchPerm⁻¹ * (h a 0 * p)

theorem edge35 (p : P) (a : X) (i : Y) :
    Across (acted D3 p) (acted D5 (step35 p a i)) := by
  have e := across_start.map (h a i * p)
  rw [← acted_mul,acted_mul D3,fixed (show Carries D3 D3 (h a i) from h3 a i)] at e
  exact e

theorem edge53 (p : P) (a : X) :
    Across (acted D5 p) (acted D3 (step53 p a)) := by
  have e := (across_start.map (step53 p a)).flip
  unfold step53 at e
  rw [← acted_mul,mul_inv_cancel_left,acted_mul D5,fixed (show Carries D5 D5 (h a 0) from h5 _ _)] at e
  exact e

structure PathWord where
  x : X
  y : X
  z : X
  t : X
  a : X
  b : Y
  u : X
  v : Y

def travel (w : PathWord) : P :=
  let P1 := step35 1 w.u w.v
  let P2 := step53 P1 w.x
  let P3 := step35 P2 w.y 0
  let P4 := step53 P3 w.z
  let P5 := step35 P4 w.t 0
  h w.a w.b * P5

theorem travel_aff (w : PathWord) : travel w ∈ affine := by
  have p35 (p : P) (hp : p ∈ affine) (a i) :
      step35 p a i ∈ affine := affine.mul_mem match_mem (affine.mul_mem (h_aff a i) hp)
  have p53 (p : P) (hp : p ∈ affine) (a) :
      step53 p a ∈ affine := affine.mul_mem (affine.inv_mem match_mem)
        (affine.mul_mem (h_aff a 0) hp)
  exact affine.mul_mem (h_aff _ _) (p35 _ (p53 _ (p35 _ (p53 _ (p35 _ affine.one_mem
    _ _) _) _ _) _) _ _)

theorem travel_zero (w : PathWord) : travel w 0 = 0 := by
  have m : matchPerm 0 = 0 := rfl
  have n : matchPerm⁻¹ 0 = 0 := rfl
  simp only [travel,step35,step53,Equiv.Perm.mul_apply,Equiv.Perm.one_apply,m,n,h_zero]

theorem travel_five (w : PathWord) : Five (acted D5 (travel w)) := by
  let P1 := step35 1 w.u w.v
  let P2 := step53 P1 w.x
  let P3 := step35 P2 w.y 0
  let P4 := step53 P3 w.z
  let P5 := step35 P4 w.t 0
  have first := edge35 1 w.u w.v
  rw [acted_id] at first
  change Five (acted D5 (h w.a w.b * P5))
  rw [acted_mul,fixed (show Carries D5 D5 (h w.a w.b) from h5 _ _)]
  exact ⟨_,_,_,_,first,edge53 P1 w.x,edge35 P2 w.y 0,edge53 P3 w.z,edge35 P4 w.t 0⟩

theorem five_move (E : Space 32) (e : Five E) (u : X) (v : Y) :
    Five (acted E (h u v)) := by
  obtain ⟨U,V,W,Z,a,b,c,d,f⟩ := e
  have g := a.map (h u v)
  rw [fixed (show Carries D3 D3 (h u v) from h3 _ _)] at g
  exact ⟨_,_,_,_,g,b.map _,c.map _,d.map _,f.map _⟩

end
end ThreeWeight.General.Peer32.Metric
