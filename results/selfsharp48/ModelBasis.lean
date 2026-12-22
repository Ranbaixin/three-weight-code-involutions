module
public import Uniform
import all Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The nine image masks are 8, 4, 128, 32, 16, 256, 3, 1, 64 in this order. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Eight
open Finset Bias Slice
open scoped Classical
set_option maxHeartbeats 2800000

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

def coords (v : V) : Nine :=
  (((v 3,v 2,v 7),(v 5,v 4,v 8)),v 1,v 0+v 1,v 6)

def toV : Nine →+ V where
  toFun z := ![z.2.2.1+z.2.1,z.2.1,z.1.1.2.1,z.1.1.1,z.1.2.2.1,z.1.2.1,z.2.2.2,z.1.1.2.2,z.1.2.2.2]
  map_zero' := by funext i; fin_cases i <;> rfl
  map_add' := by
    intro x y
    funext i
    fin_cases i
    · change x.2.2.1+y.2.2.1+(x.2.1+y.2.1) = x.2.2.1+x.2.1+(y.2.2.1+y.2.1)
      ac_rfl
    all_goals rfl

theorem invert : Function.LeftInverse coords toV := by
  rintro ⟨⟨x,y⟩,i,j,k⟩
  change ((x,y),i,j+i+i,k) = _
  rw [add_assoc,show ∀ a : Slice.Bit, a+a=0 by decide,add_zero]

def centre (x : B3) : ℤ := if x = 0 then 1 else -1

def std (t : Nine) : ℤ :=
  let x := t.1.1
  let y := t.1.2
  let f := centre x * centre y
  let m := f * (if leftBit x = 1 then leftBit y else -1)
  let n := f * (if rightBit x = 1 then rightBit y else -1)
  if t.2.1 = 0 then
    if t.2.2.1 = 0 then f * m * n * bitSign t.2.2.2 else m
  else if t.2.2.1 = 0 then -f else n

theorem explicit (t : Nine) : standard t = std t := by
  have eq (x : B3) : pole x = centre x := by
    by_cases h : x = 0 <;> simp [pole,centre,h]
  simp only [standard,pattern,std,first,mixed,eq,neg_mul,neg_neg]

theorem compare : ∀ n : Fin 512, evaluate n.val (polynomials 0) = std (coords (bits n.val)) := by decide +kernel

theorem canonical_model : Canonical model := by
  have bij : Function.Bijective toV :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨invert.injective,by
      simp only [Nine,Space,B3,Slice.Bit,Fintype.card_prod,ZMod.card,card]⟩
  have surj : Function.Surjective (fun i : Fin 512 => bits i.val) := by
    apply ((Fintype.bijective_iff_injective_and_card _).mpr _).2
    refine ⟨?_,by rw [Fintype.card_fin,card]⟩
    intro i j h
    exact Fin.ext ((bits_number i).symm.trans ((congrArg number h).trans (bits_number j)))
  refine ⟨AddEquiv.ofBijective toV bij,fun t => ?_⟩
  change model (toV t) = _
  rw [explicit]
  have aux (v : V) : model v = std (coords v) := by
    obtain ⟨n,rfl⟩ := surj v
    change evaluate (number (bits n.val)) _ = _
    rw [bits_number]
    exact compare n
  rw [aux,invert]

end ThreeWeight.Unrestricted.Eight

