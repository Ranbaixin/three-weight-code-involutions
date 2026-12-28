module
public import Orbit32Reduction

/-! Common permutations of coordinates, indexed by the five bits of the
polynomial basis. Each of the first five is an involution. -/
@[expose] public section
namespace ThreeWeight.General.Sharp32.Orbit32
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def toggles : Fin 5 → Fin 32 → Fin 32 :=
  ![![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,25,24,27,26,29,28,31,30],
    ![2,3,0,1,6,7,4,5,10,11,8,9,14,15,12,13,18,19,16,17,22,23,20,21,26,27,24,25,30,31,28,29],
    ![4,5,6,7,0,1,2,3,12,13,14,15,8,9,10,11,20,21,22,23,16,17,18,19,28,29,30,31,24,25,26,27],
    ![8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7,24,25,26,27,28,29,30,31,16,17,18,19,20,21,22,23],
    ![16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]

def toggle (i : Fin 5) : Equiv.Perm (Fin 32) where
  toFun := toggles i
  invFun := toggles i
  left_inv := (show ∀ k j, toggles k (toggles k j) = j by decide +kernel) i
  right_inv := (show ∀ k j, toggles k (toggles k j) = j by decide +kernel) i

def multiplyX : Equiv.Perm (Fin 32) where
  toFun := ![0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,5,7,1,3,13,15,9,11,21,23,17,19,29,31,25,27]
  invFun := ![0,18,1,19,2,16,3,17,4,22,5,23,6,20,7,21,8,26,9,27,10,24,11,25,12,30,13,31,14,28,15,29]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

end
end ThreeWeight.General.Sharp32.Orbit32
