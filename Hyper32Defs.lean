module
public import Deep32Base
public import Four32

/-! Binary quotient coordinates and three model hyperplanes. -/
@[expose] public section
namespace ThreeWeight.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Sharp32.Orbit32 Deep32

/-- The quotient by C has one binary dimension. Its values on the last ten
rows are t. Adding multiples of the first row does not change these values. -/
def Mark (r : Rows) (t : Point) (C : Space 32) : Prop :=
  Module.finrank B C = 10 ∧ ones ∈ C ∧
    ∃ v : W, ∀ i : Fin 10, r i.succ + t i • v ∈ C

/-- Replace a pivot by the constant and eliminate the quotient coordinate. -/
def axis (r : Rows) (t : Point) (k : Fin 10) : Rows :=
  Fin.cons 0 (fun i : Fin 10 => if i = k then ones else r i.succ + t i • r k.succ)

def cut (r : Rows) (t : Point) (k : Fin 10) : Space 32 := shifted (axis r t k) 0

def first : Point := ![1,0,0,0,0,0,0,0,0,0]
def second : Point := ![0,0,0,0,0,1,0,0,0,0]
def together : Point := ![1,0,0,0,0,1,0,0,0,0]

def model : Fin 5 → Space 32 :=
  ![cut rows3 first 0, cut rows3 together 0, cut rows5 first 0,
    cut rows5 together 0, cut rows3 second 5]

def limits : Fin 5 → ℕ := ![10,20,10,20,160]


end
end ThreeWeight.General.Hyper32
