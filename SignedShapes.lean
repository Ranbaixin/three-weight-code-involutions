module
public import OtherRanks

/-! Record the actual signed shapes and the allowable changes on the two axes. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Eight
open scoped Classical
set_option maxHeartbeats 3200000

noncomputable def ref (x y : Tri) := -(pole x * pole y)
noncomputable def both (x y : Tri) (u v : B) :=
  pole x * pole y * bitSign (u*v+(u+v))
noncomputable def diag (r : Fin 3) (x y : Tri) : ℤ :=
  match r with
  | 0 => -(pole x * pole y * bitSign (x.1*y.1+x.1))
  | 1 => -(pole x * pole y * bitSign (x.1*y.1+x.2.1*y.2.1+(x.1+y.2.1)))
  | 2 => pole x * pole y * bitSign (x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2)

abbrev Plane := Tri × Tri
abbrev Change := Plane ≃ₗ[B] Plane
def keeps (e : Change) : Prop := ∀ z, ref (e z).1 (e z).2 = ref z.1 z.2

def axes (L R : Tri ≃ₗ[B] Tri) : Change := LinearEquiv.prodCongr L R
def swapAxes (L R : Tri ≃ₗ[B] Tri) : Change :=
  (LinearEquiv.prodComm B Tri Tri).trans (axes L R)

theorem keep_axes (L R : Tri ≃ₗ[B] Tri) : keeps (axes L R) := by
  intro z
  change -(pole (L z.1) * pole (R z.2)) = _
  rw [keep_pole,keep_pole]; rfl

theorem keep_swap (L R : Tri ≃ₗ[B] Tri) : keeps (swapAxes L R) := by
  intro z
  change -(pole (L z.2) * pole (R z.1)) = _
  rw [keep_pole,keep_pole,mul_comm]; rfl

def coord1 : Dual := LinearMap.fst B B (B × B)
def coord2 : Dual := (LinearMap.fst B B B).comp (LinearMap.snd B B (B × B))
theorem coord1_ne : coord1≠0 :=
  fun h => one_ne_zero (show (1:B)=0 from DFunLike.congr_fun h i)
theorem coord2_ne : coord2≠0 :=
  fun h => one_ne_zero (show (1:B)=0 from DFunLike.congr_fun h j)
theorem coord_ne : coord1≠coord2 :=
  fun h => one_ne_zero (show (1:B)=0 from DFunLike.congr_fun h i)

theorem single {p : Dual} (hp : p≠0) : ∃ L : Tri ≃ₗ[B] Tri, ∀ x, p (L x)=x.1 := by
  obtain ⟨q,hq,d⟩ : ∃ q : Dual, q≠0 ∧ p≠q := by
    by_cases e : p = coord1
    · exact ⟨coord2,coord2_ne,e ▸ coord_ne⟩
    · exact ⟨coord1,coord1_ne,e⟩
  obtain ⟨L,hL⟩ := pair_frame hp hq d
  exact ⟨L,fun x => (hL x).1⟩

noncomputable def shifted (q : Plane → ℤ) (a b : Tri) (z : Plane) :=
  twist q (z.1+a) (z.2+b)

theorem sign_options (c : B) : bitSign c=1 ∨ bitSign c= -1 :=
  (by decide : ∀ z : B, bitSign z=1 ∨ bitSign z= -1) c

theorem shape36 {q : Plane → ℤ} (quad : IsQuad q) (pm : IsSign q) (t : total q= -36) :
    ∃ a b, ∀ z, shifted q a b z=ref z.1 z.2 := by
  obtain ⟨a,b,l,m,c,A,v,e,_,_,ty,hs⟩ := five_types quad pm (.inl t)
  have s := sign_options c
  rw [t] at hs
  have val : Fintype.card (LinearMap.ker A)=8 ∧ l=0 ∧ m=0 ∧ bitSign c= -1 := by
    unfold table at ty
    rcases s with s|s <;> rw [s] at hs <;> rcases ty with h|h|h|h|h <;> grind
  obtain ⟨n,rfl,rfl,hc⟩ := val
  refine ⟨a,b,fun z => ?_⟩
  simp [shifted,e,rank_zero n,hc,ref]

theorem shape28 {q : Plane → ℤ} (quad : IsQuad q) (pm : IsSign q) (t : total q= -28) :
    ∃ (a b : Tri) (l m : Dual), l≠0 ∧ m≠0 ∧
      ∀ z, shifted q a b z=both z.1 z.2 (l z.1) (m z.2) := by
  obtain ⟨a,b,l,m,c,A,v,e,hv,inc,ty,hs⟩ := five_types quad pm (.inr (.inl t))
  rw [t] at hs
  have val : Fintype.card (LinearMap.ker A)=4 ∧ l≠0 ∧ m≠0 ∧ l v=1 ∧ bitSign c=1 := by
    unfold table at ty
    rcases sign_options c with s|s <;> rw [s] at hs <;> rcases ty with h|h|h|h|h <;> grind
  obtain ⟨n,hl,hm,lv,hc⟩ := val
  obtain ⟨_,w⟩ := one_factor n inc hl lv
  rw [hv] at w
  refine ⟨a,b,l,m,hl,hm,fun z => ?_⟩
  rw [shifted,e,w,← add_assoc,sign_mul _ c,hc,mul_one]
  rfl

end ThreeWeight.Unrestricted.Four
