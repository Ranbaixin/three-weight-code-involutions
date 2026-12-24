module
public import Mark32Stabilizers
public import Pin32Lift

/-! The coordinate action on each canonical puncturing. Every equivalence
of the lifted codes is detected up to the swap of indistinguishable positions. -/
@[expose] public section
namespace ThreeWeight.General.Mark32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem move_mem (e : Bool) (k : K) : move k ∈ isometries (base e) := by
  obtain ⟨L,hL,_⟩ := lift_move e k
  exact linear_carries (rows e) (move k) L hL

def iso (e : Bool) : K ≃ isometries (base e) := by
  let f : K → isometries (base e) := fun k => ⟨move k, move_mem e k⟩
  have inj : Function.Injective f := fun _ _ h => move_inj (congrArg Subtype.val h)
  have le : Nat.card (isometries (base e)) ≤ Nat.card K := by
    rw [base_size,Nat.card_prod,Nat.card_fin,Nat.card_fin]
  exact Equiv.ofBijective f (inj.bijective_of_nat_card_le le)

def turn (e : Bool) (p : isometries (base e)) : Point →ₗ[B] Point :=
  columnAction (rows e) (base_spec e).2 p.val p.property

theorem act_turn (e : Bool) (k : K) (u : Pair) :
    turn e (iso e k) (enc u) = enc (act e k u) := by
  obtain ⟨L,hL,q⟩ := lift_move e k
  have hp : Carries (shifted (rows e) 0) (shifted (rows e) 0) (move k) := move_mem e k
  have h := bits_induced (rows e) (move k) hp L hL (form (rows e) (base_spec e).2 (enc u))
  rw [bits_form] at h
  exact h.trans (q u.1 u.2)

/-- A labelled space for each of the ten representatives over either base. -/
def liftCode (e : Bool) (u : Pair) := marked (rows e) (enc u)
def model (e : Bool) (i : Tag) := liftCode e (sample i)

theorem test (e : Bool) (u v : Pair) :
    Equivalent (liftCode e u) (liftCode e v) ↔ ∃ k : K, u = act e k v := by
  unfold liftCode
  rw [marked_action_iff _ (base_spec e).1 (base_spec e).2 (base_zero e)]
  constructor
  · rintro ⟨p,hp,eq⟩
    change enc u = turn e ⟨p,hp⟩ (enc v) at eq
    obtain ⟨k,hk⟩ := (iso e).surjective ⟨p,hp⟩
    rw [← hk,act_turn] at eq
    exact ⟨k,enc_injective eq⟩
  · rintro ⟨k,rfl⟩
    exact ⟨(iso e k).val,(iso e k).property,(act_turn e k v).symm⟩

theorem model_exhaustion (e : Bool) (a : Point) :
    ∃ i : Tag, Equivalent (marked (rows e) a) (model e i) := by
  obtain ⟨u,rfl⟩ := enc_surjective a
  obtain ⟨i,k,h⟩ := normal_form e u
  exact ⟨i,(test e u (sample i)).mpr ⟨k,h⟩⟩

theorem model_distinct (e : Bool) (i j : Tag) (p : Equivalent (model e i) (model e j)) :
    i = j := by
  obtain ⟨k,h⟩ := (test e (sample i) (sample j)).mp p
  exact ((normal_unique e i j k).mp h).1

theorem model_order (e : Bool) (i : Tag) : Nat.card (isometries (model e i)) = size i := by
  let p := fun k : K => sample i = act e k (sample i)
  let q := fun g : isometries (base e) => enc (sample i) = turn e g (enc (sample i))
  have h : ∀ k, p k ↔ q (iso e k) := by
    intro k
    unfold p q
    rw [act_turn, enc_injective.eq_iff]
  have c : Nat.card (Subtype q) = stabilizerSize i :=
    (Nat.card_congr (Equiv.subtypeEquiv (iso e) h)).symm.trans (stabilizer_size e i)
  unfold model liftCode
  rw [marked_aut_count _ (base_spec e).1 (base_spec e).2 (base_zero e)]
  simp only [repeats]
  exact congrArg (fun n : ℕ => n * (if i = 3 then 2 else 1)) c

end
end ThreeWeight.General.Mark32
