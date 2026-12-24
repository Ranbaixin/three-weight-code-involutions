module
public import Pin32LiftOrbit
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

/-! Ten generator values specify a functional on a model.  The resulting
code can also be used directly as a ten-row span with one column replaced. -/
@[expose] public section
namespace ThreeWeight.General.Pin32
open Sharp32 Sharp32.Orbit32 Sep32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

def gen (r : Rows) (i : Fin 10) : shifted r 0 := ⟨_,row_mem r 0 i⟩

theorem gen_expand (r : Rows) (x : shifted r 0) :
    ∃ a : Point, (∑ i, a i • gen r i) = x := by
  obtain ⟨a,h⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp x.property
  refine ⟨a,Subtype.ext ?_⟩
  change (shifted r 0).subtype (∑ i, a i • gen r i) = x.val
  rw [map_sum]
  simp only [map_smul]
  exact h

def bits (r : Rows) (f : (shifted r 0) →ₗ[B] B) : Point := fun i => f (gen r i)

theorem bits_injective (r : Rows) : Function.Injective (bits r) := by
  intro f g eq
  apply LinearMap.ext
  intro x
  obtain ⟨a,h⟩ := gen_expand r x
  rw [← h,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,show f (gen r i) = g (gen r i) from congrFun eq i]

theorem bits_bijective (r : Rows) (hk : Module.finrank B (shifted r 0) = 10) :
    Function.Bijective (bits r) := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨bits_injective r,?_⟩
  rw [form_count _ hk,Nat.card_eq_fintype_card]
  simp [Point,B,ZMod.card]

def bitEquiv (r : Rows) (hk : Module.finrank B (shifted r 0) = 10) :
    ((shifted r 0) →ₗ[B] B) ≃ Point := Equiv.ofBijective _ (bits_bijective r hk)

def form (r : Rows) (hk : Module.finrank B (shifted r 0) = 10) (c : Point) :
    (shifted r 0) →ₗ[B] B := (bitEquiv r hk).symm c

@[simp] theorem bits_form (r : Rows) (hk : Module.finrank B (shifted r 0) = 10)
    (c : Point) : bits r (form r hk c) = c := (bitEquiv r hk).apply_symm_apply c

@[simp] theorem form_bits (r : Rows) (hk : Module.finrank B (shifted r 0) = 10)
    (f : (shifted r 0) →ₗ[B] B) : form r hk (bits r f) = f :=
  (bitEquiv r hk).symm_apply_apply f

@[simp] theorem form_gen (r : Rows) (hk : Module.finrank B (shifted r 0) = 10)
    (c : Point) (i : Fin 10) : form r hk c (gen r i) = c i :=
  congrFun (bits_form r hk c) i

theorem bits_coordinate (r : Rows) (j : Fin 32) :
    bits r (coordinate (shifted r 0) j) = column r j := by
  funext i
  change row r 0 i j = column r j i
  rw [row_value,add_zero]

/-- Keep the leading row and change only column zero of the ten generator rows. -/
def insertColumn (r : Rows) (c : Point) : Rows :=
  Fin.cons (r 0) (fun i j => if j = 0 then c i else r i.succ j)

def marked (r : Rows) (c : Point) : Space 32 := shifted (insertColumn r c) 0

@[simp] theorem insertColumn_zero (r : Rows) (c : Point) :
    column (insertColumn r c) 0 = c := by
  funext i
  simp [column,insertColumn]

theorem insertColumn_other (r : Rows) (c : Point) {j : Fin 32} (h : j ≠ 0) :
    column (insertColumn r c) j = column r j := by
  funext i
  simp [column,insertColumn,h]

theorem attach_gen (r : Rows) (f : (shifted r 0) →ₗ[B] B) (i : Fin 10) :
    attach (shifted r 0) f (gen r i) = row (insertColumn r (bits r f)) 0 i := by
  funext j
  rw [row_value,add_zero]
  by_cases h : j = 0
  · rw [h,attach_zero,insertColumn_zero]
    rfl
  · rw [attach_other _ _ h,insertColumn_other _ _ h]
    change row r 0 i j = column r j i
    rw [row_value,add_zero]

theorem extended_bits (r : Rows) (f : (shifted r 0) →ₗ[B] B) :
    extended (shifted r 0) f = marked r (bits r f) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨a,h⟩ := gen_expand r x
    rw [← h,map_sum]
    apply (marked r (bits r f)).sum_mem
    intro i _
    rw [map_smul,attach_gen]
    exact (marked r (bits r f)).smul_mem _ (row_mem _ _ _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨gen r i,attach_gen r f i⟩

theorem extended_form (r : Rows) (hk : Module.finrank B (shifted r 0) = 10)
    (c : Point) : extended (shifted r 0) (form r hk c) = marked r c := by
  rw [extended_bits,bits_form]

theorem marked_injective (r : Rows) (hk : Module.finrank B (shifted r 0) = 10)
    (hz : ∀ x : shifted r 0, x.val 0 = 0) : Function.Injective (marked r) := by
  intro a b e
  rw [← extended_form r hk,← extended_form r hk] at e
  have h := extended_injective _ hz e
  exact (bitEquiv r hk).symm.injective h

theorem marked_over (r : Rows) (hw : Allowed (shifted r 0))
    (hk : Module.finrank B (shifted r 0) = 10)
    (hz : ∀ x : shifted r 0, x.val 0 = 0) (c : Point) : Over (shifted r 0) (marked r c) := by
  rw [← extended_form r hk]
  exact extended_over _ hw hk hz _

theorem marked_parity (r : Rows) (hw : Allowed (shifted r 0))
    (hk : Module.finrank B (shifted r 0) = 10)
    (hz : ∀ x : shifted r 0, x.val 0 = 0) (c : Point) : parityAt (marked r c) 0 := by
  rw [← extended_form r hk]
  exact extended_parity _ hw hz _

theorem marked_unique (r : Rows) (hk : Module.finrank B (shifted r 0) = 10)
    (hz : ∀ x : shifted r 0, x.val 0 = 0) (C : Space 32) (h : Over (shifted r 0) C) :
    ∃! c : Point, marked r c = C := by
  obtain ⟨f,eq,_⟩ := extended_unique C _ h
  have t := (extended_bits r f).symm.trans eq
  exact ⟨bits r f,t,fun _ e => marked_injective r hk hz (e.trans t.symm)⟩

theorem transports_gen (r : Rows) (p : P) (hp : Carries (shifted r 0) (shifted r 0) p)
    (f g : (shifted r 0) →ₗ[B] B) :
    transports (shifted r 0) p f g ↔
      ∀ i : Fin 10, f (gen r i) = g (induced (shifted r 0) p hp (gen r i)) := by
  rw [transports_iff _ _ hp]
  exact ⟨fun h i => congrFun (congrArg (bits r) h) i,
    fun h => bits_injective r (funext h)⟩

theorem marked_iff (r : Rows) (hw : Allowed (shifted r 0))
    (hk : Module.finrank B (shifted r 0) = 10)
    (hz : ∀ x : shifted r 0, x.val 0 = 0) (a b : Point) :
    Equivalent (marked r a) (marked r b) ↔
      ∃ p : P, ∃ hp : Carries (shifted r 0) (shifted r 0) p,
        ∀ i : Fin 10, a i = form r hk b (induced (shifted r 0) p hp (gen r i)) := by
  rw [← extended_form r hk,← extended_form r hk,extended_iff _ hw hk hz]
  constructor
  · rintro ⟨p,hp,t⟩
    have e := (transports_gen r p hp _ _).mp t
    simp only [form_gen] at e
    exact ⟨p,hp,e⟩
  · rintro ⟨p,hp,t⟩
    refine ⟨p,hp,(transports_gen r p hp _ _).mpr ?_⟩
    simpa only [form_gen] using t

end
end ThreeWeight.General.Pin32
