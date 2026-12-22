module

public import Certificate
import all Moments
import all Layers
import Mathlib.Tactic.FinCases

/-! A row certificate for the column obstruction. All tests use affine
four-dimensional sums and joint row membership, including at zero. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint
open Finset
open scoped Classical

abbrev K := Fin 6 → ZMod 2
abbrev Four := Fin 4 → ZMod 2
abbrev Row := Tag → ℤ
abbrev Domain := K → Row → Prop

def low : K →ₗ[ZMod 2] V where
  toFun z := ![z 0,z 1,z 2,z 3,z 4,z 5,0,0,0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' c x := by funext i; fin_cases i <;> simp

theorem off {z : K} (hz : z ≠ 0) (t : B) : low z + high t ≠ 0 := by
  intro h
  apply hz
  funext i
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  fin_cases i <;> simp [low,high] at * <;> assumption

structure Face where
  b : Tag
  o : K
  d : Four →ₗ[ZMod 2] K

noncomputable def rows (A : Generator) (l : Tag) (x : K) (b : Tag) : ℤ :=
  layer A high (l + b) (low x)

/-- No injectivity of the parametrization is needed. -/
theorem face_sum (A : Generator) (l : Tag) (f : Face) :
    16 ∣ ∑ t : Four, rows A l (f.o + f.d t) f.b := by
  unfold rows layer
  rw [sum_comm]
  apply dvd_sum
  intro i _
  by_cases ok : tagged A high (l+f.b) i
  · simp only [ok,ite_true]
    let p := ((LinearMap.proj i).comp (A.comp (low.comp f.d))).toAddMonoidHom
    have id (t : Four) : bitSign (A (low (f.o + f.d t)) i) =
        sign (A (low f.o) i) * sign (p t) := by
      rw [map_add,map_add,Pi.add_apply]
      exact sign_add _ _
    simp_rw [id]
    rw [← mul_sum,orthogonal]
    apply dvd_mul_of_dvd_right
    split
    · rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]; decide
    · exact dvd_zero _
  simp [ok]

noncomputable def atRow (f : Face) (z : K) (r : Row) : ℤ :=
  ∑ t : Four, if f.o + f.d t = z then r f.b else 0

noncomputable def charge (fs : List Face) (z : K) (r : Row) : ℤ :=
  (fs.map (fun f => atRow f z r)).sum

theorem joint_sum (A : Generator) (l : Tag) (fs : List Face) :
    16 ∣ ∑ z, charge fs z (rows A l z) := by
  induction fs with
  | nil => simp [charge]
  | cons f tail ih =>
    simp only [charge,List.map_cons,List.sum_cons,sum_add_distrib]
    apply dvd_add _ ih
    unfold atRow
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true]
    exact face_sum A l f

/-- A leaf witnesses a row-wise constant residue whose sum is nonzero.
A split can refine a single row or a collection of rows. -/
inductive Refutes : Domain → Prop where
  | leaf {D : Domain} (fs : List Face) (c : K → ℤ)
      (localTest : ∀ z r, D z r → 16 ∣ charge fs z r - c z)
      (bad : ¬ 16 ∣ ∑ z, c z) : Refutes D
  | split {D left right : Domain} (z : K) (p : Row → Prop)
      (hl : ∀ x r, D x r → (x = z → p r) → left x r)
      (hr : ∀ x r, D x r → (x = z → ¬ p r) → right x r)
      (a : Refutes left) (b : Refutes right) : Refutes D

theorem Refutes.sound {D : Domain} (cert : Refutes D) (A : Generator) (l : Tag) :
    (∀ z, D z (rows A l z)) → False := by
  induction cert with
  | leaf fs c test bad =>
    intro h
    have d := dvd_sum (s := univ) fun z _ => test z _ (h z)
    rw [sum_sub_distrib] at d
    apply bad
    have m := dvd_sub (joint_sum A l fs) d
    simpa only [sub_sub_cancel] using m
  | split z p hl hr _ _ il ir =>
    intro h
    by_cases dec : p (rows A l z)
    · exact il fun x => hl _ _ (h x) (fun e => e.symm ▸ dec)
    · exact ir fun x => hr _ _ (h x) (fun e => e.symm ▸ dec)

def admissible (s : ℤ) (z : K) (r : Row) : Prop :=
  if z = 0 then
    ∀ b, r b = 6 - bitSign (b e₁) - bitSign (b e₂) - bitSign (b e₃) +
      s * bitSign (b (e₁+e₂+e₃))
  else
    ∃ a : B → ℤ, (∀ t, if model (low z + high t) = 1 then a t = 0
      else a t = 1 ∨ a t = -1) ∧ ∀ b, r b = ∑ t, a t * bitSign (b t)

/-- Translation of the layer labels twists one row by a single character. -/
theorem admissible_of_lift {A : Generator} (h : Lift model A) :
    ∃ (l : Tag) (s : ℤ), (s = 1 ∨ s = -1) ∧ ∀ z, admissible s z (rows A l z) := by
  obtain ⟨l,s,hs,size⟩ := h.sizes high high_injective model_axis
  refine ⟨l,s,hs,?_⟩
  intro z
  unfold admissible
  split
  · rename_i hz
    subst z
    simpa only [rows,map_zero] using size
  · rename_i hz
    obtain ⟨a,ha,eq⟩ := h.row model_sign high (low z) (off hz)
    refine ⟨fun t => a t * bitSign (l t),?_,?_⟩
    · intro t
      have u := ha t
      by_cases f : model (low z + high t) = 1 <;> simp only [f, ↓reduceIte] at u ⊢
      · simp [u]
      · rcases u with e|e <;> rw [e,bitSign] <;> split <;> decide
    · intro b
      rw [rows,eq]
      apply sum_congr rfl
      intro t _
      rw [LinearMap.add_apply,show bitSign (l t + b t) = bitSign (l t) * bitSign (b t)
        from sign_add _ _,mul_assoc]

theorem noColumns_of_certificates (a : Refutes (admissible (-1)))
    (b : Refutes (admissible 1)) : NoColumns := by
  rintro ⟨A,h⟩
  obtain ⟨l,s,hs,mem⟩ := admissible_of_lift h
  rcases hs with rfl|rfl
  · exact b.sound A l mem
  · exact a.sound A l mem

end ThreeWeight.Unrestricted.Joint
