module
public import Orbit32Moves
public import Orbit32Parent3
import Mathlib.Tactic.FinCases

/-! The five shears for the power-3 graph and the nonzero high orbit.
All column equalities and the orbit certificate are checked by reduction. -/
@[expose] public section
namespace ThreeWeight.General.Sharp32.Orbit32
open ThreeWeight.General.Sep32
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096

private def masks3 : Fin 5 → Fin 5 → Fin 5 → B :=
  ![![![0,0,0,0,1],![0,1,0,1,0],![0,1,1,0,1],![0,0,0,0,1],![0,0,1,0,1]],
    ![![0,0,1,1,0],![1,0,0,0,0],![1,0,1,0,0],![0,0,0,0,0],![0,0,1,1,1]],
    ![![0,1,0,1,0],![0,0,0,0,0],![1,1,0,0,1],![0,0,0,1,1],![1,1,0,1,1]],
    ![![0,1,1,0,0],![1,0,0,0,1],![0,0,0,0,1],![0,0,1,0,0],![0,1,1,0,1]],
    ![![1,0,0,0,0],![0,0,0,1,0],![1,0,1,1,0],![1,0,1,0,0],![1,1,1,1,0]]]

private def offsets3 : Fin 5 → Point :=
  ![![1,0,0,0,0,1,0,0,0,0],
    ![0,1,0,0,0,0,0,0,1,0],
    ![0,0,1,0,0,0,1,0,1,0],
    ![0,0,0,1,0,0,1,0,1,1],
    ![0,0,0,0,1,0,1,1,1,0]]

theorem shifts3 : Translations rows3 :=
  translations_of_shears rows3 good3 toggle masks3 offsets3
    (by decide +kernel) (by decide +kernel)

private def rotate3 : Point →ₗ[B] Point where
  toFun x :=
    ![x 4,
    x 0,
    x 1 + x 4,
    x 2,
    x 3,
    x 7,
    x 8,
    x 7 + x 9,
    x 5 + x 8,
    x 6 + x 9]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ac_rfl
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [smul_eq_mul, mul_add]

private def path3 : Fin 31 → Point :=
  ![![0,0,0,0,0,1,0,0,0,0],
    ![0,0,0,0,0,0,0,0,1,0],
    ![0,0,0,0,0,0,1,0,1,0],
    ![0,0,0,0,0,0,1,0,1,1],
    ![0,0,0,0,0,0,1,1,1,0],
    ![0,0,0,0,0,1,1,1,1,1],
    ![0,0,0,0,0,1,1,0,0,0],
    ![0,0,0,0,0,0,0,0,1,1],
    ![0,0,0,0,0,0,1,1,1,1],
    ![0,0,0,0,0,1,1,0,1,0],
    ![0,0,0,0,0,0,1,0,0,1],
    ![0,0,0,0,0,0,0,1,0,0],
    ![0,0,0,0,0,1,0,1,0,0],
    ![0,0,0,0,0,1,0,1,1,0],
    ![0,0,0,0,0,1,1,1,0,0],
    ![0,0,0,0,0,1,0,1,1,1],
    ![0,0,0,0,0,1,1,0,0,1],
    ![0,0,0,0,0,0,0,1,1,0],
    ![0,0,0,0,0,1,1,1,1,0],
    ![0,0,0,0,0,1,1,1,0,1],
    ![0,0,0,0,0,1,0,0,1,0],
    ![0,0,0,0,0,0,1,0,0,0],
    ![0,0,0,0,0,0,0,0,0,1],
    ![0,0,0,0,0,0,0,1,0,1],
    ![0,0,0,0,0,1,0,0,0,1],
    ![0,0,0,0,0,0,0,1,1,1],
    ![0,0,0,0,0,1,1,0,1,1],
    ![0,0,0,0,0,0,1,1,0,0],
    ![0,0,0,0,0,1,0,1,0,1],
    ![0,0,0,0,0,1,0,0,1,1],
    ![0,0,0,0,0,0,1,1,0,1]]

theorem high3 : HighOrbit rows3 :=
  high_of_cycle rows3 good3 multiplyX rotate3 path3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem complete3 : Complete rows3 :=
  ⟨good3,shifts3,high3,by decide +kernel,by decide +kernel⟩

end
end ThreeWeight.General.Sharp32.Orbit32
