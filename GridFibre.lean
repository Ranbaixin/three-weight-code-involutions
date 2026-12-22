module

public import GridCover
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Powerset

/-! Generate a singleton-tag layer from any fixed zero-tag layer by
placing the missing two bits at each of sixteen cells. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Grid
open Finset

abbrev Cell := J × J
abbrev Triple := Cell × J
def index (i : Block) (v : Point) : Cell := (atBlock (left i) v,atBlock (right i) v)
def pack (i : Block) (v : Point) : Triple := (index i v,atBlock i v)

theorem pack_injective (i : Block) : Function.Injective (pack i) := by
  intro u v e
  have eq (k : Block) : atBlock k u = atBlock k v := by
    have h := congrArg Prod.fst e
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    have d := congrArg Prod.snd e
    fin_cases i <;> fin_cases k <;> first | exact a | exact b | exact d
  have pair (k : Block) : u (unit (aIdx k)) = v (unit (aIdx k)) ∧
      u (unit (bIdx k)) = v (unit (bIdx k)) :=
    (by decide +kernel : ∀ a b x y : Bit, enc a b = enc x y → a = x ∧ b = y) _ _ _ _ (eq k)
  have same (j : Fin 6) : u (unit j) = v (unit j) := by
    fin_cases j
    · exact (pair 0).1
    · exact (pair 0).2
    · exact (pair 1).1
    · exact (pair 1).2
    · exact (pair 2).1
    · exact (pair 2).2
  apply LinearMap.ext
  intro x
  have spread : x = ∑ j, x j • unit j := by
    funext k
    simp [Finset.sum_apply,unit,Pi.smul_apply]
  rw [spread,map_sum,map_sum]
  simp only [map_smul,same]

def cover (M : Table) (c : Cell) : Finset (Finset J) :=
  powersetCard (M c.1 c.2).toNat univ

def place (M : Table) : List Cell → Finset (Finset Triple)
  | [] => {∅}
  | c :: rest => (cover M c).biUnion fun U =>
      (place M rest).image fun T => (U.image (Prod.mk c)) ∪ T

def cells := keys.flatMap fun x => keys.map fun y => (x,y)
def lifts (S : Finset Point) (i : Block) (T : Table) :=
  place (T - table i S) cells

open scoped Classical

noncomputable def part (S : Finset Point) (i : Block) (c : Cell) :=
  S.filter (fun v => index i v = c)

theorem cell_count (S : Finset Point) (i : Block) (c : Cell) :
    table i S c.1 c.2 = ((part S i c).card : ℤ) := by
  have h (v : Point) : (if c.1 = atBlock (left i) v then
      (if c.2 = atBlock (right i) v then (1 : ℤ) else 0) else 0) =
      (if index i v = c then 1 else 0) := by
    simp only [index,Prod.ext_iff]
    split_ifs <;> grind
  simp only [table,h,part,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem place_mem (S : Finset Point) (i : Block) (L : List Cell) :
    ((S.filter (fun v => index i v ∈ L)).image (pack i)) ∈ place (table i S) L := by
  induction L with
  | nil => simp [place]
  | cons c rest ih =>
    let U := (part S i c).image (atBlock i)
    have inj : Set.InjOn (atBlock i) ↑(part S i c) := by
      intro x hx y hy e
      have a := (mem_filter.mp hx).2
      have b := (mem_filter.mp hy).2
      apply pack_injective i
      exact Prod.ext (a.trans b.symm) e
    have hu : U ∈ cover (table i S) c := by
      rw [cover,cell_count,Int.toNat_natCast,mem_powersetCard]
      exact ⟨subset_univ _,card_image_of_injOn inj⟩
    rw [place]
    refine mem_biUnion.mpr ⟨_,hu,mem_image.mpr ⟨_,ih,?_⟩⟩
    have eq : U.image (Prod.mk c) = (part S i c).image (pack i) := by
      rw [show U = (part S i c).image (atBlock i) from rfl,image_image]
      apply image_congr
      intro x hx
      exact Prod.ext (mem_filter.mp hx).2.symm rfl
    rw [eq,← image_union]
    congr 1
    ext v
    simp [part,and_or_left]

theorem inLifts {s : ℤ} {P : Prefix} (c : Candidate s P) (hs : s = 1 ∨ s = -1)
    (i : Block) :
    ∃ T ∈ atlas, (P (label i)).image (pack i) ∈ lifts (P 0) i T := by
  have all (a : Cell) : a ∈ cells := by
    rcases a with ⟨x,y⟩
    revert x y
    decide +kernel
  refine ⟨_,inAtlas c hs i,?_⟩
  rw [lifts,joint,add_sub_cancel_left]
  simpa only [all,filter_true_of_mem (fun _ _ => trivial)] using place_mem (P (label i)) i cells

end ThreeWeight.Unrestricted.Joint.Grid
