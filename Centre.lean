module
public import LayerLists
import Mathlib.Tactic.FinCases

/-! Normalize an ordered point in each singleton layer simultaneously.
The mask of the zero layer does not change. No code automorphism is used. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Grid
open Finset Anchor
open scoped Classical
set_option maxHeartbeats 2000000

def shearMap (a : Block → Point) : K →ₗ[F] B where
  toFun z i := a i (unit (aIdx i)) * z (aIdx i) + a i (unit (bIdx i)) * z (bIdx i)
  map_add' x y := by funext i; simp only [Pi.add_apply,mul_add]; ac_rfl
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add]
    rw [mul_left_comm,mul_left_comm (a i (unit (bIdx i)))]

theorem shear_ok (a : Block → Point) (z : K) (t : B) :
    model (low z + high (t + shearMap a z)) = model (low z + high t) := by
  obtain ⟨n,rfl⟩ := digit_bijective.2 z
  have h (j : Block) (w : n.val &&& (3 <<< (2*j.val)) = 0) :
      shearMap a (digit n) j = 0 := by
    have eq : digit n (aIdx j) = 0 ∧ digit n (bIdx j) = 0 := by
      revert n j
      decide +kernel
    simp [shearMap,eq.1,eq.2]
  have tm : plane n (shearMap a (digit n)) = 0 := by
    have aux (r : Block) :
        (if n.val &&& (3 <<< (2*r.val)) = 0 then (LinearMap.proj r : Tag) else 0)
          (shearMap a (digit n)) = 0 := by
      split
      · exact h _ (by assumption)
      · rfl
    have t0 := aux 0
    have t1 := aux 1
    have t2 := aux 2
    rw [plane,LinearMap.add_apply,LinearMap.add_apply]
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) t0 t1) t2).trans (by decide)
  rw [digit_low,model_planes,model_planes,map_add,tm,add_zero]

def turn (a : Block → Point) : Sym where
  E := LinearEquiv.refl _ _
  H := LinearEquiv.refl _ _
  S := shearMap a
  model_eq := shear_ok a
  size_eq _ _ := rfl
  keep _ h := h
  unit j := ⟨j,rfl⟩

def turnPt (a : Block → Point) (i : Block) (v : Point) : Point :=
  v + (label i).comp (shearMap a)

theorem turnZero (a : Block → Point) (P : Prefix) : (turn a).act 0 P 0 = P 0 := by
  have eq : (turn a).move 0 0 = id := by
    funext v
    apply LinearMap.ext
    intro z
    change v z + (0 + 0) = v z
    simp
  have z : (turn a).back 0 = 0 := by ext; simp [Sym.back]
  rw [Sym.act,eq,z,image_id]

theorem turnList (a : Block → Point) (P : Prefix) (i : Block) (vs : List Point)
    (l : vs.Perm (P (label i)).toList) :
    (vs.map (turnPt a i)).Perm (((turn a).act 0 P (label i)).toList) := by
  have eq : (turn a).move 0 (label i) = turnPt a i := by
    funext v
    apply LinearMap.ext
    intro z
    change v z + (0 + shearMap a z i) = v z + shearMap a z i
    rw [zero_add]
  have back : (turn a).back (label i) = label i := by ext; rfl
  have inj : Function.Injective (turnPt a i) := fun _ _ e => add_right_cancel e
  rw [Sym.act,eq,back]
  apply (l.map _).trans
  apply (List.perm_ext_iff_of_nodup ((P (label i)).nodup_toList.map inj) (Finset.nodup_toList _)).mpr
  intro y
  simp

private theorem axes (i j : Block) (ne : i ≠ j) :
    aIdx i ≠ aIdx j ∧ aIdx i ≠ bIdx j ∧ bIdx i ≠ aIdx j ∧ bIdx i ≠ bIdx j := by
  revert i j
  decide

theorem keepCell (a : Block → Point) (i : Block) (v : Point) :
    cellNo i (turnPt a i v) = cellNo i v := by
  have other (j : Block) (e : i ≠ j) : atBlock j (turnPt a i v) = atBlock j v := by
    obtain ⟨l,m,n,o⟩ := axes i j e
    simp [atBlock,turnPt,label,shearMap,unit,l,m,n,o]
  rw [cellNo,other (left i) ((by decide : ∀ j, j ≠ left j) i),other (right i) ((by decide : ∀ j, j ≠ right j) i)]
  rfl

theorem eraseBlock (a : Block → Point) (i : Block) : atBlock i (turnPt a i (a i)) = 0 := by
  have ne : aIdx i ≠ bIdx i := by revert i; decide
  have d : ∀ x : Bit, x+x = 0 := by decide
  simp [atBlock,turnPt,label,shearMap,unit,ne,Ne.symm ne,d,enc]

theorem centred {L : List ℕ} {vs : List Point} (i : Block) (a : Block → Point)
    (e : vs.map (cellNo i) = L) (h : vs.head? = some (a i)) :
    (vs.map (turnPt a i)).map value ∈ anchored4 i L := by
  have eq : (vs.map (turnPt a i)).map (cellNo i) = L := by
    simpa only [List.map_map,Function.comp_def,keepCell] using
      (show (vs.map (turnPt a i)).map (cellNo i) = vs.map (cellNo i) by
        simp only [List.map_map,Function.comp_def,keepCell]).trans e
  rw [← eq]
  cases vs with
  | nil => contradiction
  | cons v vs =>
    have z : v = a i := by simpa using h
    subst v
    rw [List.map_cons]
    exact anchored_fills (eraseBlock a i)

end ThreeWeight.Unrestricted.Joint.Grid
