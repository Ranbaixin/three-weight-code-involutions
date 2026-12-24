module
public import Odd32Cover

/-! Three tables represent a supplement to the code in a translation-stable subspace. -/
@[expose] public section
namespace ThreeWeight.General.Odd32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- Packed linear part L and quadratic part Q of a code, with a quadratic
supplement A and two cubic blocks B,C. -/
structure Tables where
  L : ℕ
  Q : ℕ
  A : ℕ
  B : ℕ
  C : ℕ

namespace Tables
variable (f : Tables)

/-- 11 low bits are enough for a codeword. -/
def code (k : ℕ) :=
  (if k % 2 = 0 then 0 else 4294967295) ^^^ load f.L (idx (k >>> 1)) ^^^
    load f.Q (idx (k >>> 6))

def extra (a b c : I) := load f.A a ^^^ load f.B b ^^^ load f.C c

def unpack (k : ℕ) :=
  f.code k ^^^ f.extra (idx (k >>> 11)) (idx (k >>> 16)) (idx (k >>> 21))

def frame (D : Space 32) (x : W) : Prop :=
  ∃ w ∈ D, ∃ a b c : I, x = w + digits (f.extra a b c)

structure Data (D : Space 32) : Prop where
  inD : ∀ k, digits (f.code k) ∈ D
  zero : f.extra 0 0 0 = 0
  ha : addTable f.A
  hb : addTable f.B
  hc : addTable f.C

variable {f} {D : Space 32}

theorem unpack_mem (h : f.Data D) (k : ℕ) : f.frame D (digits (f.unpack k)) :=
  ⟨_,h.inD k,_,_,_,xor_add _ _⟩

theorem contains_D (h : f.Data D) {w : W} (hw : w ∈ D) : f.frame D w := by
  refine ⟨w,hw,0,0,0,?_⟩
  rw [h.zero,show digits 0 = 0 from funext (by decide +kernel),add_zero]

theorem frame_add (h : f.Data D) (x y : W) (hx : f.frame D x) (hy : f.frame D y) :
    f.frame D (x + y) := by
  obtain ⟨d,hd,a,b,c,rfl⟩ := hx
  obtain ⟨e,he,i,j,k,rfl⟩ := hy
  refine ⟨d+e,D.add_mem hd he,join a i,join b j,join c k,?_⟩
  simp only [extra,xor_add,digits_add h.ha,digits_add h.hb,digits_add h.hc]
  ac_rfl

theorem stable_by {p : P} (h : f.Data D) (g : p ∈ isometries D)
    (lift : ∀ z : ℕ, z = f.A ∨ z = f.B ∨ z = f.C →
      ∀ i : I, f.frame D (pull p (digits (load z i)))) :
    Stable (f.frame D) p := by
  rintro x ⟨w,hw,a,b,c,rfl⟩
  simp only [extra,xor_add,map_add]
  exact frame_add h _ _ (contains_D h (((show Carries D D p from g) w).mp hw))
    (frame_add h _ _ (frame_add h _ _ (lift _ (Or.inl rfl) a)
      (lift _ (Or.inr (Or.inl rfl)) b)) (lift _ (Or.inr (Or.inr rfl)) c))

def step (r : ℕ) (i : I) := idx (load r i)

abbrev rotates (r z : ℕ) :=
  ∀ i j : I, (load z i).testBit (R j).val = (load z (step r i)).testBit j.val

theorem rotation {r z : ℕ} (h : rotates r z) (n : ℕ) (i : I) :
    pull (R ^ n) (digits (load z i)) = digits (load z ((step r)^[n] i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    change pull R (pull (R ^ n) (digits (load z i))) = _
    rw [ih]
    funext j
    change digits _ (R j) = _
    simp only [digits,h]

structure Motion (f : Tables) where
  a : ℕ
  b : ℕ
  c : ℕ
  rotA : rotates a f.A
  rotB : rotates b f.B
  rotC : rotates c f.C
  orbitA : ∀ i : I, ∃ n : ℕ, ∃ j : Fin 2, (step a)^[n] i = idx j.val

theorem perm_extra (m : f.Motion) (n : ℕ) (a b c : I) :
    pull (R^n) (digits (f.extra a b c)) =
    digits (f.extra ((step m.a)^[n] a) ((step m.b)^[n] b) ((step m.c)^[n] c)) := by
  simp only [extra,xor_add,map_add,rotation m.rotA,rotation m.rotB,rotation m.rotC]

theorem rotation_stable (g : R ∈ isometries D) (m : f.Motion) : Stable (f.frame D) R := by
  rintro x ⟨w,hw,a,b,c,rfl⟩
  refine ⟨pull R w,((show Carries D D R from g) w).mp hw,
    step m.a a,step m.b b,step m.c c,?_⟩
  rw [map_add]
  apply congrArg (pull R w + ·)
  simpa only [pow_one,Function.iterate_one] using perm_extra m 1 a b c

def picked (w : Fin 2 → I → ℕ) (j : Fin 2) (b c : I) := (w j b >>> (11*c.val)) % 2048

abbrev checks (f : Tables) (w : Fin 2 → I → ℕ) :=
  ∀ (j : Fin 2) (b c : I),
    pop (f.code (picked w j b c) ^^^ (1 ^^^ f.extra (idx j.val) b c)) ≤ 7

theorem reduced (h : f.Data D) (g : R ∈ isometries D) (m : f.Motion)
    {wit : Fin 2 → I → ℕ} (hw : f.checks wit)
    (x : W) (hx : f.frame D x) : Close D (unit 0 + x) := by
  obtain ⟨v,hv,a,b,c,rfl⟩ := hx
  rw [← add_assoc,add_comm (unit 0) v,add_assoc]
  apply close_shift _ hv
  obtain ⟨n,j,hj⟩ := m.orbitA a
  apply close_pull (p := R^n) ((isometries D).pow_mem g n)
  have z : pull (R^n) (unit 0) = unit 0 := by simpa only [zero_fixed] using unit_pull (R^n) 0
  rw [map_add,z,perm_extra m,hj]
  set b' := (step m.b)^[n] b
  set c' := (step m.c)^[n] c
  have hp := hw j b' c'
  rw [pop_eq,xor_add,xor_add] at hp
  exact ⟨⟨_,h.inD (picked wit j b' c')⟩,hp⟩

end Tables

end
end ThreeWeight.General.Odd32
