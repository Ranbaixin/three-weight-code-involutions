module
public import LayersEnvelope
public import Peer32Degree

/-! Public interface for the length-32 comparison. Each result is proved directly
by its namesake in ThreeWeight.General. The kernel checks the definitions. -/
@[expose] public section
namespace ThreeWeight.Layers
open Finset
open scoped Classical
noncomputable section

abbrev Space (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)

def wt {n : ℕ} (w : Fin n → ZMod 2) : ℕ :=
  (univ.filter fun i => w i ≠ 0).card

namespace Sep32
abbrev W := Fin 32 → ZMod 2
end Sep32

open Sep32
namespace Class32

def supp (a : W) := univ.filter fun i => a i ≠ 0

end Class32

namespace Sharp32

def ones : W := fun _ => 1

def Allowed (C : Space 32) : Prop :=
  ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20

def ExtendedAllowed (D : Space 32) : Prop :=
  ones ∈ D ∧ ∀ x : D, x ≠ 0 → x.val ≠ ones →
    wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20

def Equivalent (D E : Space 32) : Prop :=
  ∃ p : Equiv.Perm (Fin 32), ∀ w : W, w ∈ D ↔ (fun i => w (p i)) ∈ E

def zeros (C : Space 32) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun i : Fin 32 => ∀ x : C, x.val i = 0).card

def countAt (C : Space 32) (t : ℕ) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt x.val = t).card

def line : Space 32 := Submodule.span (ZMod 2) {ones}
def extension (C : Space 32) : Space 32 := C ⊔ line
def IsComplement (D E : Space 32) : Prop :=
  Disjoint E line ∧ extension E = D

end Sharp32

open Sharp32

namespace Group32

def order (C : Space 32) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin 32) // ∀ w : W, w ∈ C ↔ (fun i => w (p i)) ∈ C}

end Group32

namespace Design32
open Class32 (supp)

/- Every parent gives the same 3-design parameters and local intersections. -/
theorem point_design (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (i : Fin 32) :
    Nat.card {x : D // wt x.val = 12 ∧ i ∈ supp x.val} = 186 :=
  @ThreeWeight.General.Design32.point_design D hd hk i

theorem pair_design (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (i j : Fin 32) (hij : i ≠ j) :
    Nat.card {x : D // wt x.val = 12 ∧ i ∈ supp x.val ∧ j ∈ supp x.val} = 66 :=
  @ThreeWeight.General.Design32.pair_design D hd hk i j hij

theorem triple_design (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (i j k : Fin 32)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Nat.card {x : D // wt x.val = 12 ∧ i ∈ supp x.val ∧
      j ∈ supp x.val ∧ k ∈ supp x.val} = 22 :=
  @ThreeWeight.General.Design32.triple_design D hd hk i j k hij hik hjk

theorem intersection_numbers (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (a : D) (ha : wt a.val = 12) :
    Nat.card {b : D // wt b.val = 12 ∧ (supp a.val ∩ supp b.val).card = 2} = 60 ∧
    Nat.card {b : D // wt b.val = 12 ∧ (supp a.val ∩ supp b.val).card = 4} = 255 ∧
    Nat.card {b : D // wt b.val = 12 ∧ (supp a.val ∩ supp b.val).card = 6} = 180 :=
  @ThreeWeight.General.Design32.intersection_numbers D hd hk a ha

theorem split12_count (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (w : D) (hw : wt w.val = 12) :
    Nat.card {x : D // wt x.val = 12 ∧ wt (x.val + w.val) = 12} = 180 :=
  @ThreeWeight.General.Design32.split12_count D hd hk w hw

theorem split16_count (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (w : D) (hw : wt w.val = 16) :
    Nat.card {x : D // wt x.val = 12 ∧ wt (x.val + w.val) = 12} = 120 :=
  @ThreeWeight.General.Design32.split16_count D hd hk w hw

theorem split20_count (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (w : D) (hw : wt w.val = 20) :
    Nat.card {x : D // wt x.val = 12 ∧ wt (x.val + w.val) = 12} = 60 :=
  @ThreeWeight.General.Design32.split20_count D hd hk w hw

theorem span_minimum (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Submodule.span (ZMod 2) {w : W | w ∈ D ∧ wt w = 12} = D :=
  @ThreeWeight.General.Design32.span_minimum D hd hk

end Design32

namespace Mass32

def layer (D : Space 32) (y : W) (j : ℕ) : Prop :=
  (∀ x : D, j ≤ wt (x.val + y)) ∧ ∃ x : D, wt (x.val + y) = j

def near (D : Space 32) (y : W) (j : ℕ) : Finset D :=
  letI : Fintype D := Fintype.ofFinite _
  univ.filter fun x : D => wt (x.val + y) = j

def multi (D : Space 32) (y : W) := (near D y 6).card

def OddBound (D : Space 32) : Prop :=
  ∀ y : W, wt y % 2 = 1 → ∃ x : D, wt (x.val + y) ≤ 7

def profile : List ℕ := [1,32,496,4960,35960,201376,691920,842208,320199]

theorem nearest_counts (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {y : W // multi D y = 1} = 492528 * 2048 ∧
    Nat.card {y : W // multi D y = 2} = 184512 * 2048 ∧
    Nat.card {y : W // multi D y = 3} = 14880 * 2048 :=
  @ThreeWeight.General.Mass32.nearest_counts D hd hk

end Mass32

open Mass32

namespace Odd32

theorem all_odd (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) : OddBound D :=
  @ThreeWeight.General.Odd32.all_odd D hd hk

end Odd32

namespace Deep32

abbrev far (C : Space 32) := ∀ x : C, x ≠ 0 → 12 ≤ wt x.val

theorem distribution (D : Space 32) (hd : far D) (hk : Module.finrank (ZMod 2) D = 11) :
    (∀ y : W, ∃ x : D, wt (x.val + y) ≤ 8) ∧
    (∃ y : W, ∀ x : D, 8 ≤ wt (x.val + y)) ∧
    (∀ j : ℕ, Nat.card {y : W // layer D y j} = profile.getD j 0 * 2048) :=
  @ThreeWeight.General.Deep32.distribution D hd hk

theorem quotient_counts (D : Space 32) (hd : far D)
    (hk : Module.finrank (ZMod 2) D = 11) (j : ℕ) :
    Nat.card {s : W ⧸ D // ∃ y : W, D.mkQ y = s ∧ layer D y j} =
      [1,32,496,4960,35960,201376,691920,842208,320199].getD j 0 :=
  @ThreeWeight.General.Deep32.quotient_counts D hd hk j

theorem deepest (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    (∀ y : W, ∃ x : C, wt (x.val + y) ≤ 12) ∧
    (∀ x : C, 12 ≤ wt (x.val + ones)) ∧
    (∀ y : W, (∀ x : C, 12 ≤ wt (x.val + y)) ↔ y + ones ∈ C) :=
  @ThreeWeight.General.Deep32.deepest C hw hk

theorem deepest_count (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    Nat.card {y : W // layer C y 12} = 1024 ∧
    Nat.card {s : W ⧸ C // ∃ y : W, C.mkQ y = s ∧ layer C y 12} = 1 :=
  @ThreeWeight.General.Deep32.deepest_count C hw hk

end Deep32

open Deep32

namespace Hit32

def hits (C : Space 32) (s : Finset (Fin 32)) : Prop :=
  ∀ x : C, wt x.val = 20 → ∃ i ∈ s, x.val i ≠ 0

def transversals (C : Space 32) : ℕ :=
  ((powersetCard 4 (univ : Finset (Fin 32))).filter (hits C)).card

theorem joint_count (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    Nat.card {q : W ⧸ C // ∃ y : W, C.mkQ y = q ∧ layer C y 4 ∧ layer C (y + ones) 10} =
      transversals C :=
  @ThreeWeight.General.Hit32.joint_count C hw hk

theorem complete {C E : Space 32} (hc : Allowed C) (kc : Module.finrank (ZMod 2) C = 10)
    (he : Allowed E) (ke : Module.finrank (ZMod 2) E = 10) :
    Equivalent C E ↔ transversals C = transversals E :=
  @ThreeWeight.General.Hit32.complete C E hc kc he ke

theorem spectrum (t : ℕ) :
    (∃ C : Space 32, Allowed C ∧ Module.finrank (ZMod 2) C = 10 ∧ transversals C = t) ↔
    t = 230 ∨ t = 305 ∨ t = 930 ∨ t = 1085 :=
  @ThreeWeight.General.Hit32.spectrum t

theorem zero_criterion (C : Space 32) (hc : Allowed C) (kc : Module.finrank (ZMod 2) C = 10) :
    zeros C = 1 ↔ 930 ≤ transversals C :=
  @ThreeWeight.General.Hit32.zero_criterion C hc kc

end Hit32

open Hit32 (transversals)

namespace Hyper32

def Liftable (C : Space 32) :=
  ∃ D : Space 32, far D ∧ Module.finrank (ZMod 2) D = 11 ∧ C ≤ D

def Eligible (C : Space 32) :=
  far C ∧ Module.finrank (ZMod 2) C = 10 ∧ Liftable C

def Member (D C : Space 32) : Prop :=
  C ≤ D ∧ Module.finrank (ZMod 2) C = 10 ∧ ones ∈ C

def parentCount (C : Space 32) : ℕ :=
  Nat.card {D : Space 32 // far D ∧ Module.finrank (ZMod 2) D = 11 ∧ C ≤ D}

theorem all_hyperplanes (D : Space 32) (hd : far D)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {C : Space 32 // Member D C} = 1023 ∧
    Nat.card {C : Space 32 // IsComplement D C} = 1024 ∧
    Nat.card {C : Space 32 // C ≤ D ∧ Module.finrank (ZMod 2) C = 10} = 2047 :=
  @ThreeWeight.General.Hyper32.all_hyperplanes D hd hk

theorem cover_bound (C : Space 32) (h : far C) (k : Module.finrank (ZMod 2) C = 10)
    (y : W) : ∃ x : C, wt (x.val + y) ≤ 12 :=
  @ThreeWeight.General.Hyper32.cover_bound C h k y

theorem extendible (C : Space 32) (h : far C) (k : Module.finrank (ZMod 2) C = 10) :
    (∃ y, layer C y 12) ↔ Liftable C :=
  @ThreeWeight.General.Hyper32.extendible C h k

theorem no_constant (C : Space 32) (h : far C) (k : Module.finrank (ZMod 2) C = 10)
    (one : ones ∉ C) : (∃ y, layer C y 12) ↔ Allowed C :=
  @ThreeWeight.General.Hyper32.no_constant C h k one

theorem one_or_two (C : Space 32) (hc : Eligible C) :
    parentCount C = 1 ∨ parentCount C = 2 :=
  @ThreeWeight.General.Hyper32.one_or_two C hc

theorem five_classes :
    ∃ R : Fin 5 → Space 32,
      (∀ i, Eligible (R i) ∧ ones ∈ R i) ∧
      (∀ i j, Equivalent (R i) (R j) → i = j) ∧
      ∀ C : Space 32, Eligible C → ones ∈ C → ∃! i, Equivalent C (R i) :=
  @ThreeWeight.General.Hyper32.five_classes

def score : Fin 9 → ℕ := ![230,930,305,1085,270,240,390,280,160]
def sizes : Fin 9 → ℕ := ![5,155,5,155,10,20,10,20,160]
def degrees : Fin 9 → ℕ := ![1,1,1,1,1,2,1,2,2]
def light : Fin 9 → ℕ := ![246,310,246,310,240,256,240,256,240]
def middle : Fin 9 → ℕ := ![527,527,527,527,542,510,542,510,542]
def heavy : Fin 9 → ℕ := ![250,186,250,186,240,256,240,256,240]

theorem nine_classes :
    ∃ R : Fin 9 → Space 32,
      (∀ i, Eligible (R i) ∧ transversals (R i) = score i) ∧
      (∀ i j, Equivalent (R i) (R j) → i = j) ∧
      ∀ C : Space 32, Eligible C → ∃! i, Equivalent C (R i) :=
  @ThreeWeight.General.Hyper32.nine_classes

theorem classification {C E : Space 32} (hc : Eligible C) (he : Eligible E) :
    Equivalent C E ↔ transversals C = transversals E :=
  @ThreeWeight.General.Hyper32.classification C E hc he

theorem catalogue (C : Space 32) (hc : Eligible C) :
    ∃! i : Fin 9, transversals C = score i ∧
      countAt C 12 = light i ∧ countAt C 16 = middle i ∧ countAt C 20 = heavy i ∧
      Group32.order C = sizes i ∧ parentCount C = degrees i ∧
      Nat.card {s : W ⧸ C // ∃ y : W, C.mkQ y = s ∧ layer C y 12} = degrees i ∧
      Nat.card {y : W // layer C y 12} = degrees i * 1024 :=
  @ThreeWeight.General.Hyper32.catalogue C hc

theorem labelled :
    Nat.card {C : Space 32 // Eligible C} * 4960 = 3567 * Nat.factorial 32 ∧
    Nat.card {C : Space 32 // Eligible C ∧ parentCount C = 1} * 4960 = 3040 * Nat.factorial 32 ∧
    Nat.card {C : Space 32 // Eligible C ∧ parentCount C = 2} * 4960 = 527 * Nat.factorial 32 :=
  @ThreeWeight.General.Hyper32.labelled

def commonProfile (C : Space 32) : Prop :=
  Module.finrank (ZMod 2) C = 10 ∧ ExtendedAllowed C ∧
    countAt C 12 = 240 ∧ countAt C 16 = 542 ∧ countAt C 20 = 240

theorem boundary :
    ∃ C E : Space 32, commonProfile C ∧ commonProfile E ∧
      (∀ t : ℕ, countAt C t = countAt E t) ∧
      transversals C = 160 ∧ transversals E = 272 ∧ Liftable C ∧ ¬ Liftable E :=
  @ThreeWeight.General.Hyper32.boundary

end Hyper32

namespace Peer32

def Optimal (D : Space 32) : Prop :=
  far D ∧ Module.finrank (ZMod 2) D = 11

def Adj (D E : Space 32) : Prop :=
  Optimal D ∧ Optimal E ∧ E ≠ D ∧ Module.finrank (ZMod 2) (D ⊓ E : Space 32) = 10

theorem degrees (D : Space 32) (hd : far D) (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {E : Space 32 // Adj D E ∧ Equivalent D E} = 496 ∧
    Nat.card {E : Space 32 // Adj D E ∧ ¬ Equivalent D E} = 31 ∧
    Nat.card {E : Space 32 // Adj D E} = 527 :=
  @ThreeWeight.General.Peer32.degrees D hd hk

end Peer32

end
end ThreeWeight.Layers
