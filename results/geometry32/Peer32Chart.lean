module
public import Peer32Neighbours

/-! Recognition of the two-step charts by normalized field coordinates. -/
@[expose] public section
namespace ThreeWeight.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32 Hyper32

namespace Squares
open Metric Group32
open scoped Fin.CommRing

/-- The charts at the two ends of the standard edge. -/
def A (j : X) := matchPerm * h j 0
def B (i : X) := matchPerm⁻¹ * (h i 0 * matchPerm)
def left (j : X) := acted D5 (A j)
def right (i : X) := acted D3 (B i)

theorem B0 (i : X) : B i 0 = 0 := by
  change matchPerm⁻¹ (h i 0 (matchPerm 0)) = _
  rw [show matchPerm 0 = 0 from rfl,h_zero]
  rfl

/- Index 0 is also used for field zero. Only nonzero field elements occur
in the ratios. The lookup after taking a residue always checks the full key. -/
def ix (x : I) : X :=
  ⟨(get 719976087585702537242947323940304841317326324736 x).val % 31,Nat.mod_lt _ (by decide)⟩

def scale (a : X) : X :=
  ⟨((23204105223722880367683320402626317470276829217 >>> (5*a.val)) &&& 31) % 31,
    Nat.mod_lt _ (by decide)⟩

theorem ix_h (a : X) (b : Y) {x : I} (hx : x ≠ 0) :
    ix (h a b x) = a + doublePower b * ix x := by
  have e : Sep32.orbit (ix x) = x :=
    (by decide +kernel : ∀ u : I, u ≠ 0 → Sep32.orbit (ix u) = u) x hx
  conv_lhs => rw [← e,h_orbit]
  exact (by decide +kernel : ∀ v : X, ix (Sep32.orbit v) = v) _

def delta (f : I → I) (x : I) := ix (f x) - ix (f 1)

def ratio (f : I → I) (x : I) := scale (delta f 2) * delta f x

def key (f : I → I) := (ratio f 2).val * 32768 + (ratio f 4).val * 1024 +
  (ratio f 8).val * 32 + (ratio f 16).val

theorem ratio_h (p : P) (z : p 0 = 0) (a : X) (b : Y) (x : I) (hx : x ≠ 0) :
    ratio ⇑(h a b * p) x = ratio p x := by
  have nz (t : I) (ht : t ≠ 0) : p t ≠ 0 := fun e => ht (p.injective (e.trans z.symm))
  have d (t : I) (ht : t ≠ 0) : delta ⇑(h a b * p) t = doublePower b * delta p t := by
    change ix (h a b (p t)) - ix (h a b (p 1)) = _
    rw [ix_h _ _ (nz _ ht),ix_h _ _ (nz _ (by decide)),add_sub_add_left_eq_sub,
      ← mul_sub]
    rfl
  have n : delta p 2 ≠ 0 := by
    intro e
    have k := sub_eq_zero.mp e
    have u : ∀ i : I, i ≠ 0 → Sep32.orbit (ix i) = i := by decide +kernel
    exact (by decide : (2:I) ≠ 1) (p.injective
      ((u _ (nz 2 (by decide))).symm.trans ((congrArg Sep32.orbit k).trans
        (u _ (nz 1 (by decide))))))
  have m : ∀ v : Y, ∀ t : X, t ≠ 0 → scale (doublePower v*t) * doublePower v = scale t :=
    by decide +kernel
  rw [ratio,ratio,d _ (by decide),d _ hx,← mul_assoc,m b _ n]

theorem key_h (p : P) (z : p 0 = 0) (a : X) (b : Y) :
    key ⇑(h a b * p) = key p := by
  unfold key
  rw [ratio_h p z a b _ (by decide),ratio_h p z a b _ (by decide),
      ratio_h p z a b _ (by decide),ratio_h p z a b _ (by decide)]

def find (k : ℕ) : ℕ :=
  let u := (7233560578675043937230802137373652620620017257806092427206053683796934676791359706836355552909166209893108973852411900595049252592770477303067394537173917167064234820293010678661636043638453411606660445728522648619285648929477211118886802290523890515967 >>> (5*(k % 168))) &&& 31
  if (1554911638622277016093331236032925404515846292574001142566989132411426084232101207306532500905256363776047891410139145792242319364143427183050271883756515997556669655927725125971994511460 >>> (20*u)) &&& 1048575 = k then u else 31

def bend (i : X) (x : I) := get ntab (fast i 0 (get mtab x))

theorem bend_eq (i : X) : bend i = ⇑(B i) := by
  funext x
  simp [bend,forward_correct,backward_correct,fast_correct,B]

theorem found (i : X) : find (key (B i)) = i.val := by
  rw [← bend_eq]
  exact (by decide +kernel : ∀ u : X, find (key (bend u)) = u.val) i


end Squares

end
end ThreeWeight.General.Peer32
