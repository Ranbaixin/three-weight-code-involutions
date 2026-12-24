module
public import Peer32MetricPoly
public import Peer32MetricPath
public import Peer32MetricFast

/-! Evaluate the certificate paths and polynomial models by certified finite lookups. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def forward (w : PathWord) (x : I) : I :=
  let s := get mtab (fast w.u w.v x)
  let t := get ntab (fast w.x 0 s)
  let u := get mtab (fast w.y 0 t)
  let v := get ntab (fast w.z 0 u)
  let z := get mtab (fast w.t 0 v)
  fast w.a w.b z

theorem forward_eq (w : PathWord) (x : I) : forward w x = travel w x := by
  simp only [forward,fast_correct,forward_correct,backward_correct]
  rfl

def fastMon (i : Y) (x : C) (t : I) :=
  match x with
  | none => 0
  | some a => fast a i t

theorem fastMon_eq (i : Y) (x : C) (t : I) : fastMon i x t = mon i x t := by
  cases x
  · rfl
  · exact fast_correct _ _ _

def fastPoly (c : Y → C) (x : I) : I :=
  fastMon 0 (c 0) x ^^^ fastMon 1 (c 1) x ^^^ fastMon 2 (c 2) x ^^^
    fastMon 3 (c 3) x ^^^ fastMon 4 (c 4) x

theorem fastPoly_eq (c : Y → C) (x : I) : fastPoly c x = poly c x := by
  simp only [fastPoly,fastMon_eq]
  rfl

end
end ThreeWeight.General.Peer32.Metric
