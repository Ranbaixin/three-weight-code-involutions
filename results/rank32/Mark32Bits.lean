module
public import Complete32
public import Pin32
public import Mathlib.Tactic.FinCases

/-! Two five-bit blocks for a free column. The explicit tables refer to the
same basis and permutations as the 31-point complements. -/
@[expose] public section
namespace ThreeWeight.General.Mark32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

abbrev I := Fin 32
abbrev A := Fin 31
abbrev J := Fin 5
abbrev K := A × J
abbrev Pair := I × I

def F : P where
  toFun := ![0,1,4,5,16,17,20,21,10,11,14,15,26,27,30,31,13,12,9,8,29,28,25,24,7,6,3,2,23,22,19,18]
  invFun := ![0,1,27,26,2,3,25,24,19,18,8,9,17,16,10,11,4,5,31,30,6,7,29,28,23,22,12,13,21,20,14,15]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def readBit (x : I) (i : ℕ) : B := ((x.val >>> i) % 2 : ℕ)

def enc (u : Pair) : Point :=
  ![readBit u.1 0, readBit u.1 1, readBit u.1 2, readBit u.1 3, readBit u.1 4,
    readBit u.2 0, readBit u.2 1, readBit u.2 2, readBit u.2 3, readBit u.2 4]

theorem enc_injective : Function.Injective enc := by
  have test : ∀ x y : I, readBit x 0 = readBit y 0 → readBit x 1 = readBit y 1 →
      readBit x 2 = readBit y 2 → readBit x 3 = readBit y 3 → readBit x 4 = readBit y 4 → x = y := by
    decide +kernel
  intro u v e
  exact Prod.ext
    (test _ _ (congrFun e 0) (congrFun e 1) (congrFun e 2) (congrFun e 3) (congrFun e 4))
    (test _ _ (congrFun e 5) (congrFun e 6) (congrFun e 7) (congrFun e 8) (congrFun e 9))

theorem enc_surjective : Function.Surjective enc := by
  apply (enc_injective.bijective_of_nat_card_le _).2
  simp [Pair, I, Point, B, Nat.card_eq_fintype_card, ZMod.card]

def rot (e : Bool) : P := if e then R ^ (5:ℕ) else R ^ (3:ℕ)
def rows (e : Bool) : Rows := if e then rows5 else rows3
abbrev base (e : Bool) := shifted (rows e) 0

theorem base_good (e : Bool) : Good (rows e) := by
  cases e
  · exact good3
  · exact good5

theorem base_spec (e : Bool) : Allowed (base e) ∧ Module.finrank B (base e) = 10 :=
  shifted_spec (rows e) (base_good e) 0

theorem base_zero (e : Bool) : ∀ x : base e, x.val 0 = 0 := by
  cases e
  · exact zero3
  · exact zero5

theorem base_size (e : Bool) : Nat.card (isometries (base e)) = 155 := by
  have pos := (zeros_pos_iff (base e)).mpr ⟨0,base_zero e⟩
  rw [← Group32.order_isometries, Group32.complement_automorphisms _
    (base_spec e).1 (base_spec e).2,ite_eq_right pos.ne']

def move (k : K) : P := R ^ k.1.val * F ^ k.2.val

theorem move_inj : Function.Injective move := by
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  have x : (R ^ a.val * F ^ i.val) 1 = (R ^ b.val * F ^ j.val) 1 :=
    DFunLike.congr_fun e 1
  have h : ∀ a : A, ∀ i : J, (R ^ a.val * F ^ i.val) 1 = Sep32.orbit a := by
    decide +kernel
  rw [h,h] at x
  have r : a = b := (by decide +kernel : ∀ c d : A, Sep32.orbit c = Sep32.orbit d → c=d) _ _ x
  subst b
  have v : F ^ i.val = F ^ j.val := mul_left_cancel e
  have s : i = j := (by decide +kernel :
    ∀ i j : J, (F ^ i.val) 2 = (F ^ j.val) 2 → i=j) _ _ (DFunLike.congr_fun v 2)
  subst j
  rfl

end
end ThreeWeight.General.Mark32
