module
public import Sieve32Ten

/-! The penultimate cosets of a binary [31,10] code of distance at least twelve. -/
@[expose] public section
namespace ThreeWeight.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

open Distance31
open Class32 (cancelFun)

variable {C : Space 31} (hd : Distance31.far C) (hk : Module.finrank B C = 10)

include hd in
theorem units_unique (x y : C) (i j : Fin 31)
    (p : x.val + single31 i = y.val + single31 j) : x = y ∧ i = j := by
  have v : x.val + y.val = single31 i + single31 j := by
    have r := congrArg (fun w => w + single31 j) p
    change x.val + single31 i + single31 j = y.val + single31 j + single31 j at r
    rw [add_assoc,add_assoc y.val,cancelFun,add_zero] at r
    rw [← r,← add_assoc,cancelFun,zero_add]
  have e : x = y := by
    by_contra ne
    have z := hd (x+y) (Base31.sum_ne ne)
    change 12 ≤ wt (x.val+y.val) at z
    rw [v] at z
    have u := small (single31 i) (single31 j)
    rw [weight_singleton,weight_singleton] at u
    omega
  have r := add_left_cancel (by rwa [e] at p : y.val + single31 i = y.val + single31 j)
  refine ⟨e,?_⟩
  by_contra h
  have a := congrFun r i
  simp [single31,h] at a

include hd hk in
theorem ten_count : Nat.card {y : Distance31.Word // Ten C y} = 31 * 1024 := by
  let f : C × Fin 31 → {y : Distance31.Word // Ten C y} := fun p =>
    ⟨anti (p.1.val + single31 p.2),(ten_iff hd hk _).mpr ⟨p.1,by
      rw [anti_involutive _,← add_assoc,cancelFun,zero_add,weight_singleton]⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ g
    have q := units_unique hd x y i j (anti_involutive.injective (congrArg Subtype.val g))
    exact Prod.ext q.1 q.2
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := (ten_iff hd hk _).mp y.property
    obtain ⟨i,t⟩ := (wt_eq_one _).mp hx
    refine ⟨(x,i),Subtype.ext ?_⟩
    change anti (x.val+single31 i) = y.val
    rw [←t,← add_assoc,cancelFun,zero_add,anti_involutive]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩),Nat.card_prod,Nat.card_fin,
    Module.natCard_eq_pow_finrank (K := ZMod 2),hk,Nat.card_eq_fintype_card,ZMod.card]
  decide

end
end ThreeWeight.General.Sieve32
