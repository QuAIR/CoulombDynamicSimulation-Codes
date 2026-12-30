module

public import CoulombDynamics.Leaf.TraceKick

/-!
# Arithmetic ranks of full and narrow slots

These formulas read and write unbounded integers. The finite slot
bounds are recovered from legality, so rejected addresses need no
out-of-range conversion proof.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

namespace SlotMath

def coordinate (r i j : ℕ) : ℤ := (↑(i / (4*r)^j % (4*r)) : ℤ) - 2*r

def decodeFull (r i : ℕ) : Lattice := fun j => coordinate r i j.val

def encodeAxis {d : ℕ} (r : ℕ) (v : Fin d → ℤ) : ℕ :=
  ∑ i, (v i + 2*r).toNat * (4*r)^i.val

def blockSize (r : ℕ) (B : ℝ) := (4*r)^2 * offsetCount r B

def slots (r : ℕ) (B : ℝ) := 3*(2*blockSize r B)

def sideIndex (r : ℕ) (B : ℝ) (i : ℕ) := i % (2*blockSize r B)

def axis (r : ℕ) (B : ℝ) (i : ℕ) : Fin 3 :=
  ⟨(i / (2 * blockSize r B)) % 3, Nat.mod_lt _ (by decide)⟩

def transverse (r : ℕ) (B : ℝ) (i : ℕ) : Fin 2 → ℤ :=
  fun k => coordinate r (sideIndex r B i % blockSize r B / offsetCount r B) k.val

def decodeNarrow (r : ℕ) (B : ℝ) (u : Lattice) (i : ℕ) : Lattice :=
  let a := axis r B i
  let j := sideIndex r B i
  let v := transverse r B i
  let z := upperRoot u B a v - (j % blockSize r B % offsetCount r B)
  let x : ℤ := if j / blockSize r B = 1 then z else -(z:ℤ)
  Fin.insertNth (α:=fun _ => ℤ) a ((x-u a)/2) v

def encodeNarrow (r : ℕ) (B : ℝ) (u v : Lattice) : ℕ :=
  let x := relativeOut u v
  let a := firstAxis x
  let t := v ∘ a.succAbove
  let off := upperRoot u B a t - (x a).natAbs
  off + offsetCount r B * encodeAxis r t +
    blockSize r B * (if 0 ≤ x a then 1 else 0) + 2*blockSize r B * a.val

def count (narrow : Bool) (r : ℕ) (B : ℝ) := if narrow then slots r B else (4*r)^3

def decode (narrow : Bool) (r : ℕ) (B : ℝ) (u : Lattice) (i : ℕ) : Lattice :=
  if narrow then decodeNarrow r B u i else decodeFull r i

def encode (narrow : Bool) (r : ℕ) (B : ℝ) (u v : Lattice) : ℕ :=
  if narrow then encodeNarrow r B u v else encodeAxis r v

variable {r : ℕ} {B : ℝ} {u v : Lattice}

theorem decode_full (i : Fin ((4*r)^3)) :
    readFull ((fullRank r).symm i) = decodeFull r i.val := rfl

theorem encode_full (h : boxRadius v < 2*r) :
    (fullRank r (packFull v h)).val = encodeAxis r v := rfl

theorem axis_eq (i : Fin (slots r B)) :
    axis r B i.val = ((narrowRank r B).symm i).1 := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (((narrowRank r B).symm i).1).isLt

theorem sign_eq (i : Fin (slots r B)) :
    ((narrowRank r B).symm i).2.1 = true ↔ sideIndex r B i.val / blockSize r B = 1 := by
  change ((⟨_,_⟩ : Fin 2) == (1:Fin 2)) = true ↔ _
  rw [beq_iff_eq,← Fin.val_inj]
  rfl

theorem decode_narrow (u : Lattice) (i : Fin (slots r B)) :
    readNarrow u ((narrowRank r B).symm i) = decodeNarrow r B u i.val := by
  unfold decodeNarrow readNarrow
  simp only [axis_eq i,sign_eq i]
  rfl

theorem encode_narrow (h : Candidate u r B v) (hr : 0 < r) (hn : B < (r:ℝ)^2) :
    (narrowRank r B (packNarrow h hr hn)).val = encodeNarrow r B u v := by
  have he (z : ℤ) :
      (finTwoEquiv.symm (decide (0 ≤ z))).val = (if 0 ≤ z then 1 else 0) := by
    by_cases hz : 0 ≤ z <;> simp [hz] <;> rfl
  simp only [encodeNarrow,← he]
  rfl

end SlotMath
end CoulombDynamics.Leaf
