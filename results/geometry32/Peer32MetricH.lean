module
public import Peer32Walk
public import Peer32Linear
public import Mathlib.Tactic.Ring
import all Aut32Moves

/-! Linear coordinates for the order-155 point stabilizer in the parent group. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev X := Fin 31
abbrev Y := Fin 5

def doublePower : Y → X := ![1,2,4,8,16]

theorem power_add (i j : Y) : doublePower (i+j) = doublePower i * doublePower j := by
  revert i j
  decide +kernel

def h (a : X) (i : Y) : P := R ^ a.val * frobenius ^ i.val

theorem h3 (a : X) (i : Y) : h a i ∈ isometries D3 :=
  (isometries D3).mul_mem ((isometries D3).pow_mem stable3 _)
    ((isometries D3).pow_mem (square D3 (.inl rfl)) _)

theorem h5 (a : X) (i : Y) : h a i ∈ isometries D5 := by
  rw [← common_group card3 card5]
  exact h3 a i

theorem h_aff (a : X) (i : Y) : h a i ∈ affine := in_affine (h3 a i)

theorem h_zero (a : X) (i : Y) : h a i 0 = 0 := by
  revert a i
  decide +kernel

theorem h_xor (a : X) (i : Y) (x y : I) : h a i (x ^^^ y) = h a i x ^^^ h a i y := by
  have e : h a i (x ^^^ y) = (h a i x ^^^ h a i y) ^^^ h a i 0 := h_aff a i x y
  rw [e,h_zero]
  exact (by decide +kernel : ∀ z : I, z ^^^ 0 = z) _

theorem h_one : h 0 0 = 1 := by
  change R ^ (0:ℕ) * frobenius ^ (0:ℕ) = 1
  rw [pow_zero,pow_zero,one_mul]

theorem h_orbit (a : X) (i : Y) (b : X) :
    h a i (Sep32.orbit b) = Sep32.orbit (a+doublePower i*b) := by
  have hf : ∀ j : Y, ∀ x : X,
      (frobenius ^ j.val) (Sep32.orbit x) = Sep32.orbit (doublePower j * x) := by
    decide +kernel
  have hr : ∀ j x : X, (R ^ j.val) (Sep32.orbit x) = Sep32.orbit (j+x) := by
    decide +kernel
  rw [h,Equiv.Perm.mul_apply,hf,hr]

theorem h_mul (a b : X) (i j : Y) :
    h a i * h b j = h (a+doublePower i*b) (i+j) := by
  apply Equiv.Perm.ext
  intro t
  rw [Equiv.Perm.mul_apply]
  by_cases ht : t = 0
  · rw [ht,h_zero,h_zero,h_zero]
  obtain ⟨n,e⟩ := reaches t ht
  rw [walk] at e
  rw [← e,h_orbit,h_orbit,h_orbit,power_add]
  congr 1
  ring

theorem h_inv (a : X) (i : Y) : (h a i)⁻¹ = h (-(doublePower (-i)*a)) (-i) := by
  apply inv_eq_of_mul_eq_one_left
  rw [h_mul,neg_add_cancel,neg_add_cancel,h_one]

theorem h_inj : Function.Injective (fun k : X × Y => h k.1 k.2) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  have x : h a i 1 = h b j 1 := DFunLike.congr_fun e 1
  change h a i (Sep32.orbit 0) = h b j (Sep32.orbit 0) at x
  rw [h_orbit,h_orbit,mul_zero,mul_zero,add_zero,add_zero] at x
  have r : a = b := (by decide +kernel : ∀ c d : X, Sep32.orbit c = Sep32.orbit d → c=d) _ _ x
  subst b
  have v : frobenius ^ i.val = frobenius ^ j.val := mul_left_cancel e
  have s : i = j := (by decide +kernel :
    ∀ i j : Y, (frobenius ^ i.val) 2 = (frobenius ^ j.val) 2 → i=j) _ _ (DFunLike.congr_fun v 2)
  subst j
  rfl

theorem h_exhaust (p : P) (hp : p ∈ isometries D3) (hz : p 0 = 0) :
    ∃ a i, p = h a i := by
  have origin (x : I) : ∃ q ∈ isometries D3, q 0 = x := by
    by_cases hx : x = 0
    · exact ⟨1,(isometries D3).one_mem,hx.symm⟩
    obtain ⟨k,rfl⟩ := reaches x hx
    exact ⟨_,(isometries D3).mul_mem ((isometries D3).pow_mem stable3 k)
      (shift D3 (.inl rfl)),rfl⟩
  choose z zmem zzero using origin
  let k (x : I) : P := if x = 0 then 1 else z x
  have kzero (x : I) : k x 0 = x := by
    by_cases v : x = 0
    · subst x; simp [k]
    · simp [k,v,zzero]
  have kmem (x : I) : k x ∈ isometries D3 := by
    unfold k
    split
    · exact (isometries D3).one_mem
    · exact zmem _
  let f : I × X × Y → isometries D3 :=
    fun v => ⟨_,(isometries D3).mul_mem (kmem v.1) (h3 v.2.1 v.2.2)⟩
  have inj : Function.Injective f := by
    rintro ⟨x,a,i⟩ ⟨y,b,j⟩ e
    have m : k x * h a i = k y * h b j := congrArg Subtype.val e
    have v := DFunLike.congr_fun m 0
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,h_zero,h_zero,kzero,kzero] at v
    subst y
    exact Prod.ext rfl (h_inj (mul_left_cancel m))
  have card : Nat.card (isometries D3) ≤ Nat.card (I × X × Y) := by
    rw [card3,Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin,Nat.card_fin]
  obtain ⟨⟨x,a,i⟩,e⟩ := (inj.bijective_of_nat_card_le card).2 ⟨p,hp⟩
  have m : k x * h a i = p := congrArg Subtype.val e
  have t := DFunLike.congr_fun m 0
  rw [Equiv.Perm.mul_apply,h_zero,kzero,hz] at t
  subst x
  exact ⟨a,i,by simpa [k] using m.symm⟩

end
end ThreeWeight.General.Peer32.Metric
