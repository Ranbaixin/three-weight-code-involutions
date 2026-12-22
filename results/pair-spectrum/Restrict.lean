module
public import Bilinear

/-! A subspace restriction on the coefficient of x*y realizes intermediate ranks. -/
@[expose] public section
namespace ThreeWeight.General.Pairs

def distinct {n : ℕ} (C : Space n) : Prop :=
  (∀ i : Fin n, ∃ x : C, x.val i ≠ 0) ∧
  ∀ i j : Fin n, (∀ x : C, x.val i = x.val j) → i = j

def allThree (t n : ℕ) (C : Space n) : Prop :=
  (∃ x : C, wt x.val = (n-t)/2) ∧ (∃ x : C, wt x.val = n/2) ∧
    (∃ x : C, wt x.val = (n+t)/2)

noncomputable section
variable {F : Type} [Field F] [Algebra (ZMod 2) F] [DecidableEq F]
variable {r n : ℕ} (L : F →ₗ[ZMod 2] ZMod 2) (e : Fin n ≃ Site F)
variable (g : (Fin r → ZMod 2) →ₗ[ZMod 2] F)

def limit := (table L e).comp (LinearMap.id.prodMap (LinearMap.id.prodMap g))

omit [DecidableEq F] in
lemma access (a b : F) (c : Fin r → ZMod 2) :
    table L e (a,b,g c) ∈ (limit L e g).range :=
  ⟨(a,b,c),rfl⟩

omit [DecidableEq F] in
lemma free (a b : F) :
    table L e (a,b,0) ∈ (limit L e g).range := by
  simpa only [map_zero] using access L e g a b 0

variable (nz : ∃ z, L z = 1)
include nz

lemma no_repeats : distinct (limit L e g).range := by
  constructor
  · intro i
    by_contra! h
    apply (e i).1.property
    apply separate L nz
    intro a
    have hx := h ⟨_,free L e g a 0⟩
    simpa [table,form] using hx
  intro i j eq
  apply e.injective
  apply Prod.ext
  · apply Subtype.ext
    apply sub_eq_zero.mp
    apply separate L nz
    intro a
    rw [mul_sub,map_sub,sub_eq_zero]
    simpa [table,form] using eq ⟨_,free L e g a 0⟩
  · apply sub_eq_zero.mp
    apply separate L nz
    intro b
    rw [mul_sub,map_sub,sub_eq_zero]
    simpa [table,form] using eq ⟨_,free L e g 0 b⟩

variable [Fintype F] (size : Fintype.card F < n) (inj : Function.Injective g)
include size inj

lemma lim_inj : Function.Injective (limit L e g) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq
  have h : (a,b,g c) = (x,y,g z) := table_inj L nz e size eq
  simpa only [Prod.mk.injEq,inj.eq_iff] using h

lemma all_weights (k : ℕ) (t : ℕ) (ht : t = Fintype.card F) (u : r ≠ 0)
    (ev : 4 ∣ t) (en : 2 ∣ n) (dim : Module.finrank (ZMod 2) F = k) :
    Module.finrank (ZMod 2) (limit L e g).range = k+k+r ∧
    profile t n (limit L e g).range ∧ allThree t n (limit L e g).range := by
  subst t
  refine ⟨?_,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj (lim_inj L e g nz size inj)]
    rw [Module.finrank_prod,Module.finrank_prod,dim,Module.finrank_pi,Fintype.card_fin]
    omega
  · rintro ⟨w,⟨⟨a,b,c⟩,rfl⟩⟩ ne
    apply (three size.le ev en).mpr
    apply evaluate L nz e a b (g c)
    intro h
    apply ne
    apply Subtype.ext
    change table L e (a,b,g c) = 0
    rw [h,map_zero]
  · let v : Fin r → ZMod 2 := fun _ => 1
    have nv : v ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0,by omega⟩)
    have z : g v ≠ 0 := by rw [← g.map_zero]; exact inj.ne nv
    obtain ⟨lo,mid,hi⟩ := realized L nz e (g v) z
    dsimp only at lo mid hi
    exact ⟨⟨⟨_,access L e g 0 (g v) v⟩,by dsimp only;omega⟩,
      ⟨⟨_,free L e g 0 (g v)⟩,by dsimp only;omega⟩,
      ⟨⟨_,free L e g (g v) 0⟩,by dsimp only;omega⟩⟩

end
end ThreeWeight.General.Pairs
