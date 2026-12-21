module

public import Residues
public import RowBank
import Mathlib.Tactic.FinCases

/-! Prefix rows encoded as four ordinary lists of low column numbers. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Joint.Check
open Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def chi (x : ℕ) (z : Ix) : ℤ := if (7608434000728254870 : ℕ).testBit (x &&& z.val) then -1 else 1

def fourier (xs : List ℕ) (z : Ix) : ℤ := (xs.map (fun x => chi x z)).sum

def Encodes (S : Finset Point) (xs : List ℕ) : Prop :=
  ∀ z : Ix, fourier xs z = ∑ v ∈ S, bitSign (v (vec z))

structure Packet where
  a : List ℕ
  b : List ℕ
  c : List ℕ
  d : List ℕ
  deriving Repr, DecidableEq

def Packet.read (x : Packet) (z : Ix) : Q :=
  ⟨fourier x.a z,fourier x.b z,fourier x.c z,fourier x.d z⟩

def Packet.rep (x : Packet) (P : Prefix) :=
  Encodes (P 0) x.a ∧ Encodes (P p) x.b ∧ Encodes (P q) x.c ∧ Encodes (P u) x.d

def Packet.table (x : Packet) (s : ℤ) (z : Ix) : List Q :=
  if z.val = 0 then [⟨7+s,7+s,7+s,9-s⟩] else bank.find (key (mask z) (x.read z))

theorem Packet.fits {x : Packet} {P : Prefix} {s : ℤ} {D : Generator}
    (mem : ∀ z, pinned s P z (rows D 0 z)) (hx : x.rep P) : Fits D (x.table s) := by
  intro z
  obtain ⟨adm,hr⟩ := mem (vec z)
  unfold Packet.table
  split
  · rename_i he
    have vz : vec z = 0 := by rw [show z = 0 from Fin.ext he]; funext i; simp [vec]
    rw [admissible,ite_eq_left vz] at adm
    rw [List.mem_singleton,rest,adm,adm,adm,adm]
    change Q.mk (6-(-1)-(-1)-1+s*1) (6-(-1)-1-(-1)+s*1)
      (6-1-(-1)-(-1)+s*1) (6-(-1)-(-1)-(-1)+s*(-1)) = _
    congr 1 <;> omega
  · rename_i he
    have k : x.read z = head (rows D 0 (vec z)) := by
      rw [Packet.read,head,hr 0 (.inl rfl),hr p (.inr (.inl rfl)),
        hr q (.inr (.inr (.inl rfl))),hr u (.inr (.inr (.inr rfl))),
        hx.1 z,hx.2.1 z,hx.2.2.1 z,hx.2.2.2 z]
      rfl
    rw [k]
    exact lookup bank_ok (fun e => he (congrArg Fin.val e)) adm

structure Entry where
  packet : Packet
  cert : Tree

def verify (s : ℤ) (e : Entry) := check 10 (e.packet.table s) e.cert

theorem verify_sound {D : Generator} {P : Prefix} {s : ℤ} {e : Entry}
    (mem : ∀ z, pinned s P z (rows D 0 z)) (rep : e.packet.rep P)
    (ok : verify s e = true) : False :=
  check_sound 10 (Packet.fits mem rep) ok

def CoveredBy (s : ℤ) (es : List Entry) :=
  ∀ P D, Candidate s P → (∀ z, pinned s P z (rows D 0 z)) →
    ∃ f ∈ es, f.packet.rep P

theorem noColumns_of_tables {a b : List Entry}
    (aa : a.all (verify (-1)) = true) (bb : b.all (verify 1) = true)
    (ha : CoveredBy (-1) a) (hb : CoveredBy 1 b) : NoColumns := by
  rintro ⟨A,h⟩
  obtain ⟨s,P,D,hs,c,mem⟩ := get_prefix h
  rcases hs with rfl|rfl
  · obtain ⟨f,hf,r⟩ := hb _ _ c mem
    exact verify_sound mem r (List.all_eq_true.mp bb _ hf)
  · obtain ⟨f,hf,r⟩ := ha _ _ c mem
    exact verify_sound mem r (List.all_eq_true.mp aa _ hf)

end ThreeWeight.Unrestricted.Joint.Check
