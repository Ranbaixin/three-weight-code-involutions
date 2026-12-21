module

public import PrefixRows
import all Layers
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/- Shared mathematical definitions, with no assumptions or target proofs. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Grid
open Finset
open scoped Classical

abbrev J := Fin 4
abbrev Table := J → J → ℤ

def χ (a x : J) : ℤ :=
  if a.val &&& x.val = 1 ∨ a.val &&& x.val = 2 then -1 else 1

abbrev Bit := ZMod 2
abbrev Block := Fin 3

def aIdx (i : Block) : Fin 6 := ⟨2*i.val,by omega⟩
def bIdx (i : Block) : Fin 6 := ⟨2*i.val+1,by omega⟩
def left (i : Block) : Block := if i = 0 then 1 else 0
def right (i : Block) : Block := if i = 2 then 1 else 2
def unit (i : Fin 6) : K := fun j => if j = i then 1 else 0
def enc (x y : Bit) : J := if x = 0 then (if y = 0 then 0 else 2)
  else (if y = 0 then 1 else 3)
def atBlock (i : Block) (v : Point) := enc (v (unit (aIdx i))) (v (unit (bIdx i)))
def xBit (a : J) : Bit := if a.val &&& 1 = 0 then 0 else 1
def yBit (a : J) : Bit := if a.val &&& 2 = 0 then 0 else 1
def term (i : Block) (a : J) := xBit a • unit (aIdx i) + yBit a • unit (bIdx i)
def freq (i : Block) (a b : J) := term (left i) a + term (right i) b
def label (i : Block) : Tag := LinearMap.proj i

def table (i : Block) (S : Finset Point) : Table :=
  fun x y => ∑ v ∈ S, if x = atBlock (left i) v then
    (if y = atBlock (right i) v then 1 else 0) else 0

def joint (P : Prefix) (i : Block) : Table := table i (P 0) + table i (P (label i))

abbrev Margin := J → ℤ
def rr (M : Table) : Margin := fun i => ∑ j, M i j
def cc (M : Table) : Margin := fun j => ∑ i, M i j

def num (p q : ℤ) (R C : Margin) (i j : J) :=
  R i + C j - 2 + p * χ 1 i * χ 1 j + q * χ 2 i * χ 2 j

def opts (z : ℤ) : List ℤ := let a := z%4; [a,a+4,a+8]

def margin (a b c : ℤ) : Margin := ![a,b,c,8-a-b-c]

def margins (p q u : ℤ) : List Margin :=
  (opts u).flatMap fun a => (opts (u+2*p)).flatMap fun b =>
    (opts (u+2*q)).flatMap fun c => if a+b+c ≤ 8 then [margin a b c] else []

def keys : List J := [0,1,2,3]
def buildTable (p q : ℤ) (R C : Margin) : Table := fun i j => num p q R C i j / 4
def ok (p q : ℤ) (R C : Margin) : Bool :=
  keys.all fun i => keys.all fun j => decide (0 ≤ num p q R C i j)
def tables (p q : ℤ) : List Table :=
  [0,1,2,3].flatMap fun u =>
    (margins p q u).flatMap fun R =>
      (margins p q (2-p-q-u)).flatMap fun C =>
        if ok p q R C then [buildTable p q R C] else []

def signed : List ℤ := [-2,-1,0,1,2]
def atlas := signed.flatMap fun p => signed.flatMap fun q =>
  if |p| + |q| ≤ 2 then tables p q else []

abbrev Cell := J × J
abbrev Triple := Cell × J
def index (i : Block) (v : Point) : Cell := (atBlock (left i) v,atBlock (right i) v)
def pack (i : Block) (v : Point) : Triple := (index i v,atBlock i v)

def cover (M : Table) (c : Cell) : Finset (Finset J) :=
  powersetCard (M c.1 c.2).toNat univ

def place (M : Table) : List Cell → Finset (Finset Triple)
  | [] => {∅}
  | c :: rest => (cover M c).biUnion fun U =>
      (place M rest).image fun T => (U.image (Prod.mk c)) ∪ T

def cells := keys.flatMap fun x => keys.map fun y => (x,y)
def lifts (S : Finset Point) (i : Block) (T : Table) :=
  place (T - table i S) cells

def diag (a : J) := term 0 a + term 1 a + term 2 a

def parity (S : Finset Point) (j : Fin 6) : ℤ :=
  ∑ v ∈ S, (v (unit j)).val

def flip (x : J) : J := ⟨3 - x.val,by omega⟩

def edge (i k : Block) (D : Table) : Margin := if k = left i then rr D else cc D

end ThreeWeight.Unrestricted.Joint.Grid
