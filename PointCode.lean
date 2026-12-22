module

public import Packet
import Mathlib.Tactic.FinCases

/-! Every concrete layer supplies a list of character indices. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Check
open Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def basis (i : Fin 6) : K := fun j => if j = i then 1 else 0
def numberPt (v : Point) := code fun j => v (basis j)

def eval6 (x z : K) :=
  z 0*x 0 + z 1*x 1 + z 2*x 2 + z 3*x 3 + z 4*x 4 + z 5*x 5

set_option maxHeartbeats 12000000 in
private theorem char_aux : ∀ x z : Ix, chi x.val z = bitSign (eval6 (vec x) (vec z)) := by
  decide +kernel

theorem chi_eq (v : Point) (z : Ix) : chi (numberPt v) z = bitSign (v (vec z)) := by
  have spread (a : K) : a = a 0 • basis 0 + a 1 • basis 1 + a 2 • basis 2 +
      a 3 • basis 3 + a 4 • basis 4 + a 5 • basis 5 := by
    funext i
    fin_cases i <;> simp [basis]
  have h (a : K) : v a = eval6 (fun j => v (basis j)) a := by
    conv_lhs => rw [spread a]
    simp only [map_add,map_smul,smul_eq_mul,eval6]
  rw [numberPt,h]
  obtain ⟨x,hx⟩ := enumK.surjective (fun j => v (basis j))
  change vec x = _ at hx
  rw [← hx,code_vec,char_aux]

theorem encode_list (S : Finset Point) : Encodes S (S.toList.map numberPt) := by
  intro z
  simp only [fourier,List.map_map,Function.comp_def,chi_eq]
  exact Finset.sum_map_toList _ _

end ThreeWeight.Unrestricted.Joint.Check
