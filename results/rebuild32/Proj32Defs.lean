module
public import Universal
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi

/-! Coordinate conventions for the twenty positions outside a chosen weight-twelve word. -/
@[expose] public section
namespace ThreeWeight.General.Proj32

abbrev Vec := Fin 5 → ZMod 2

def pad (x : Vec) (i : Fin 6) : ZMod 2 :=
  if h : i.val < 5 then x ⟨i.val,h⟩ else 0

def evenRow (u : Vec) (i : Fin 6) : ZMod 2 :=
  if h : i.val < 5 then u ⟨i.val,h⟩ else ∑ j, u j

def dot (u x : Vec) : ZMod 2 := ∑ j, u j * x j

/-- Low-order bit first. Even parity positions precede odd parity positions. -/
def model : Fin 20 → Vec :=
  ![![1,1,0,0,0],
    ![0,1,1,0,0],
    ![0,0,1,1,0],
    ![1,1,1,1,0],
    ![1,0,0,0,1],
    ![1,1,1,0,1],
    ![0,0,0,1,1],
    ![1,1,0,1,1],
    ![1,0,1,1,1],
    ![0,1,1,1,1],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![0,0,1,0,0],
    ![0,0,0,1,0],
    ![1,1,0,1,0],
    ![1,0,1,1,0],
    ![0,0,0,0,1],
    ![1,0,1,0,1],
    ![0,1,1,0,1],
    ![0,1,0,1,1]]

end ThreeWeight.General.Proj32
