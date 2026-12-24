module
public import PlaneSeven
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases

/-! A full-support matrix with two affine planes attaining five and seven extensions. -/
@[expose] public section
namespace FlatPlane
open Finset FlatOrth

set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

-- Matrix I, with the low bit first in each column.
def columns : Fin 48 → W :=
  ![![1,1,0,0,0,0,0,0], ![1,1,0,0,0,0,0,0], ![0,1,0,0,0,0,0,0],
    ![0,1,0,0,0,0,0,0], ![1,0,0,0,0,0,0,0], ![1,0,0,0,0,0,0,0],
    ![1,1,1,0,0,0,0,0], ![1,1,1,0,0,0,0,0], ![1,1,0,1,0,0,0,0],
    ![1,1,0,0,1,0,0,0], ![0,0,0,1,1,0,0,0], ![1,1,0,0,0,1,0,0],
    ![0,1,0,1,0,1,0,0], ![0,0,1,0,1,1,0,0], ![0,1,0,1,1,1,0,0],
    ![0,1,1,1,1,1,0,0], ![1,1,0,0,0,0,1,0], ![0,0,0,1,0,0,1,0],
    ![0,0,1,0,1,0,1,0], ![1,1,0,1,1,0,1,0], ![0,1,1,1,1,0,1,0],
    ![0,0,1,0,0,1,1,0], ![1,1,1,1,0,1,1,0], ![0,0,1,1,0,1,1,0],
    ![0,1,0,0,1,1,1,0], ![1,0,0,0,1,1,1,0], ![0,1,0,1,1,1,1,0],
    ![1,0,1,1,1,1,1,0], ![1,1,0,1,0,0,0,1], ![1,1,1,0,1,0,0,1],
    ![1,1,0,1,1,0,0,1], ![1,0,1,0,0,1,0,1], ![1,1,0,1,0,1,0,1],
    ![1,0,0,0,1,1,0,1], ![1,0,1,1,1,1,0,1], ![0,0,1,1,1,1,0,1],
    ![0,1,1,0,0,0,1,1], ![1,0,0,1,0,0,1,1], ![1,0,1,0,1,0,1,1],
    ![0,1,0,1,1,0,1,1], ![1,0,1,1,1,0,1,1], ![1,1,0,0,0,1,1,1],
    ![1,0,0,1,0,1,1,1], ![0,1,1,1,0,1,1,1], ![1,0,0,0,1,1,1,1],
    ![0,1,1,0,1,1,1,1], ![0,0,0,1,1,1,1,1], ![1,1,1,1,1,1,1,1]]

theorem support : ∀ j, columns j ≠ 0 := by decide +kernel

-- Plane [1, 2, 108, 111], projection row masks [7, 11, 16, 35, 67, 128].
private def sevenRows : Fin 6 → W :=
  ![![1,1,1,0,0,0,0,0], ![1,1,0,1,0,0,0,0], ![0,0,0,0,1,0,0,0],
    ![1,1,0,0,0,1,0,0], ![1,1,0,0,0,0,1,0], ![0,0,0,0,0,0,0,1]]

private def sevenMap : W →ₗ[ZMod 2] Q :=
  LinearMap.pi (fun j => eval8 (sevenRows j))

private def sevenLift (x : Q) : W :=
  ![x 4, 0, x 0 + x 4, x 1 + x 4, x 2, x 3 + x 4, 0, x 5]

private theorem seven_right : ∀ y, sevenMap (sevenLift y) = y := by decide +kernel

private def sevenImage : Fin 48 → Q :=
  ![![0,0,0,0,0,0], ![0,0,0,0,0,0], ![1,1,0,1,1,0],
    ![1,1,0,1,1,0], ![1,1,0,1,1,0], ![1,1,0,1,1,0],
    ![1,0,0,0,0,0], ![1,0,0,0,0,0], ![0,1,0,0,0,0],
    ![0,0,1,0,0,0], ![0,1,1,0,0,0], ![0,0,0,1,0,0],
    ![1,0,0,0,1,0], ![1,0,1,1,0,0], ![1,0,1,0,1,0],
    ![0,0,1,0,1,0], ![0,0,0,0,1,0], ![0,1,0,0,1,0],
    ![1,0,1,0,1,0], ![0,1,1,0,1,0], ![0,0,1,1,0,0],
    ![1,0,0,1,1,0], ![1,1,0,1,1,0], ![1,1,0,1,1,0],
    ![1,1,1,0,0,0], ![1,1,1,0,0,0], ![1,0,1,0,0,0],
    ![0,0,1,0,0,0], ![0,1,0,0,0,1], ![1,0,1,0,0,1],
    ![0,1,1,0,0,1], ![0,1,0,0,1,1], ![0,1,0,1,0,1],
    ![1,1,1,0,1,1], ![0,0,1,0,1,1], ![1,1,1,1,0,1],
    ![0,1,0,1,0,1], ![1,0,0,1,0,1], ![0,1,1,1,0,1],
    ![1,0,1,1,0,1], ![0,0,1,1,0,1], ![0,0,0,1,1,1],
    ![1,0,0,0,0,1], ![0,0,0,0,0,1], ![1,1,1,0,0,1],
    ![0,1,1,0,0,1], ![0,1,1,1,1,1], ![1,1,1,1,1,1]]

private theorem seven_image : ∀ j, sevenMap (columns j) = sevenImage j := by decide +kernel

private theorem seven_plane : HasPlane columns 7 := by
  refine ⟨sevenMap, fun y => ⟨sevenLift y, seven_right y⟩, ?_⟩
  rw [show sevenMap ∘ columns = sevenImage from funext seven_image]
  exact ⟨![1,1,0,1,1,0], by decide +kernel, by decide +kernel⟩

-- Plane [1, 2, 113, 114], projection row masks [3, 4, 8, 48, 80, 128].
private def fiveRows : Fin 6 → W :=
  ![![1,1,0,0,0,0,0,0], ![0,0,1,0,0,0,0,0], ![0,0,0,1,0,0,0,0],
    ![0,0,0,0,1,1,0,0], ![0,0,0,0,1,0,1,0], ![0,0,0,0,0,0,0,1]]

private def fiveMap : W →ₗ[ZMod 2] Q :=
  LinearMap.pi (fun j => eval8 (fiveRows j))

private def fiveLift (x : Q) : W :=
  ![x 0, 0, x 1, x 2, x 4, x 3 + x 4, 0, x 5]

private theorem five_right : ∀ y, fiveMap (fiveLift y) = y := by decide +kernel

private def fiveImage : Fin 48 → Q :=
  ![![0,0,0,0,0,0], ![0,0,0,0,0,0], ![1,0,0,0,0,0],
    ![1,0,0,0,0,0], ![1,0,0,0,0,0], ![1,0,0,0,0,0],
    ![0,1,0,0,0,0], ![0,1,0,0,0,0], ![0,0,1,0,0,0],
    ![0,0,0,1,1,0], ![0,0,1,1,1,0], ![0,0,0,1,0,0],
    ![1,0,1,1,0,0], ![0,1,0,0,1,0], ![1,0,1,0,1,0],
    ![1,1,1,0,1,0], ![0,0,0,0,1,0], ![0,0,1,0,1,0],
    ![0,1,0,1,0,0], ![0,0,1,1,0,0], ![1,1,1,1,0,0],
    ![0,1,0,1,1,0], ![0,1,1,1,1,0], ![0,1,1,1,1,0],
    ![1,0,0,0,0,0], ![1,0,0,0,0,0], ![1,0,1,0,0,0],
    ![1,1,1,0,0,0], ![0,0,1,0,0,1], ![0,1,0,1,1,1],
    ![0,0,1,1,1,1], ![1,1,0,1,0,1], ![0,0,1,1,0,1],
    ![1,0,0,0,1,1], ![1,1,1,0,1,1], ![0,1,1,0,1,1],
    ![1,1,0,0,1,1], ![1,0,1,0,1,1], ![1,1,0,1,0,1],
    ![1,0,1,1,0,1], ![1,1,1,1,0,1], ![0,0,0,1,1,1],
    ![1,0,1,1,1,1], ![1,1,1,1,1,1], ![1,0,0,0,0,1],
    ![1,1,0,0,0,1], ![0,0,1,0,0,1], ![0,1,1,0,0,1]]

private theorem five_image : ∀ j, fiveMap (columns j) = fiveImage j := by decide +kernel

private theorem five_plane : HasPlane columns 5 := by
  refine ⟨fiveMap, fun y => ⟨fiveLift y, five_right y⟩, ?_⟩
  rw [show fiveMap ∘ columns = fiveImage from funext five_image]
  exact ⟨![1,0,0,0,0,0], by decide +kernel, by decide +kernel⟩

private def pack (a b : ZMod 2) (y : Q) : W :=
  ![a,b,y 0,y 1,y 2,y 3,y 4,y 5]

private def Good (x : W) : Prop :=
  x ≠ 0 → wt (fun j => eval8 (columns j)) x = 20 ∨
    wt (fun j => eval8 (columns j)) x = 24 ∨ wt (fun j => eval8 (columns j)) x = 28

private theorem slice00 : ∀ y, Good (pack 0 0 y) := by unfold Good; decide +kernel
private theorem slice01 : ∀ y, Good (pack 0 1 y) := by unfold Good; decide +kernel
private theorem slice10 : ∀ y, Good (pack 1 0 y) := by unfold Good; decide +kernel
private theorem slice11 : ∀ y, Good (pack 1 1 y) := by unfold Good; decide +kernel

theorem weights : ∀ x : W, x ≠ 0 →
    wt (fun j => eval8 (columns j)) x = 20 ∨
    wt (fun j => eval8 (columns j)) x = 24 ∨
    wt (fun j => eval8 (columns j)) x = 28 := by
  intro x
  change Good x
  let y : Q := ![x 2,x 3,x 4,x 5,x 6,x 7]
  have eq : x = pack (x 0) (x 1) y := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  have bin : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases bin (x 0) with h0 | h0 <;> rcases bin (x 1) with h1 | h1 <;> rw [h0,h1]
  · exact slice00 y
  · exact slice01 y
  · exact slice10 y
  · exact slice11 y

theorem both :
    ∃ c : Fin 48 → W, (∀ j, c j ≠ 0) ∧
      (∀ x : W, x ≠ 0 → wt (fun j => eval8 (c j)) x = 20 ∨
        wt (fun j => eval8 (c j)) x = 24 ∨ wt (fun j => eval8 (c j)) x = 28) ∧
      HasPlane c 7 ∧ HasPlane c 5 :=
  ⟨columns, support, weights, seven_plane, five_plane⟩

end FlatPlane
