module

public import CoulombDynamics.Workspace.Borrow.ReadTraffic
public import CoulombDynamics.Workspace.Borrow.Delivery

/-!
# Direct evaluation-point addresses for the two color passes

The metering and routing predicates use only the ordinal of a packed
row. In the replica case this is one prefix-column read, even if the
number of copies varies between sources. The loader pass already has
the ordinal, so its predicate never has to decode the replica.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Lookup

open Execution Model CoulombDynamics.Partition
open CoulombDynamics.Uniform (replicaOrder)
open CoulombDynamics.Frame (ScalarSample)
open ReadCursor ReadCursor.Overlay

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000

variable {n m w Q b q K c M : ℕ} {P : Parameters} {T : ℝ} {X : Type}

def wordTest [Fintype X] [DecidableEq X] (D : Seed.BinaryField) (c Q q : ℕ)
    (read : D.Coords Q q → X) (u : ℕ) (j : ZMod c) : Network X Unit :=
  (((Network.constant X (digits D.digits u)).fork (Network.route read)).thenNet
    (D.site (2*Q*q) c) |>.fork (Network.constant X (digits D.digits j.val))).thenNet
      (Network.equal D.digits)

theorem points_bits {σ : Type} [Fintype σ] (order : σ ≃ Fin (Fintype.card σ))
    (h : 2*total n σ ≤ 2^Q) (v : Packed n σ) :
    (Bounds.binary Q).bits (points Q n order h v) =
      digits (Bounds.binary Q).digits ((catalog n order).key v).val := by
  let D := Bounds.binary Q
  have hu : total n σ ≤ 2^(4*Q+1) :=
    (show total n σ ≤ 2^Q by omega).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : total n σ ≤ 2^D.digits := hu.trans (Seed.chosen_large _)
  apply value_injective
  rw [value_digits,Nat.mod_eq_of_lt (((catalog n order).key v).isLt.trans_le hd)]
  exact congrArg Fin.val (D.address_bits (catalog n order).key.toEmbedding hd v)

variable (v : ScalarSample P T b)

def site (n : ℕ) (y : Overlay.Bank P.sources) : Packed n v.Replica → ℕ
  | .inl i => i.val
  | .inr none => (n+1)/2
  | .inr (some ⟨i,j⟩) => (n+1)/2 + (column y i.val + j.val + 1)

theorem site_eq (h : 2*v.records n ≤ 2^Q) (x : Packed n v.Replica) :
    ((catalog n (replicaOrder v)).key x).val = site v n (slots v Q) x := by
  rcases x with i|(_|⟨i,j⟩)
  · rfl
  · rfl
  have he : Column v.coarse.copies (column (slots v Q)) :=
    (indexed (x:=raw v) (fun _ => rfl) (sizes v h).2.2).1
  rw [site,he.eq i.isLt.le]
  rfl

theorem meter_read (h : 2*v.records n ≤ 2^Q) (hN : 2*total n v.Replica ≤ 2^Q)
    (q K : ℕ) (j : ZMod c) (x : Packed n v.Replica) :
    (siteGuards (Bounds.binary Q) c Q q K (points Q n (replicaOrder v) hN) j x).net =
      wordTest (Bounds.binary Q) c Q q (seedAt _ K) (site v n (slots v Q) x) j := by
  simp only [siteGuards,pointGuard,pointNet,wordTest,points_bits,site_eq v h]

variable [NeZero c]

def qualifiedAt (D : Seed.BinaryField) (Q q w N : ℕ) (i : Fin K) (j : ZMod c) (u : ℕ) :
    Network (Scored (D.Coords Q q) K c w) Unit :=
  ((tagTest _ c w i).times (fitsAll _ K Q N c w)).times
    (wordTest D c Q q (fun t => .inl (seedAt _ K t)) u j)

def rows (n : ℕ) (y : Overlay.Bank P.sources) := (n+1)/2 + (column y P.sources+1)

theorem rows_eq (h : 2*v.records n ≤ 2^Q) :
    Fintype.card (Packed n v.Replica) = rows (P:=P) n (slots v Q) := by
  rw [Fintype.card_sum,Fintype.card_fin,StaticSource.count v h]
  rfl

theorem move_read (h : 2*v.records n ≤ 2^Q) (hN : 2*total n v.Replica ≤ 2^Q)
    (q w : ℕ) (hc : c ≤ M) (i : Fin K) (j : ZMod c) (x : Fin (n/2)) :
    (qualified (Bounds.binary Q) Q q w hc (points Q n (replicaOrder v) hN)
      i j (packedPairs n v.Replica x)).net =
      qualifiedAt (Bounds.binary Q) Q q w (rows (P:=P) n (slots v Q)) i j x.val := by
  simp only [qualified,qualifiedNet,qualifiedAt,pointNet,wordTest,points_bits,catalog_pairs]
  rw [← rows_eq v h]

theorem block_read (h : 2*v.records n ≤ 2^Q) (hN : 2*total n v.Replica ≤ 2^Q)
    (q w : ℕ) (hc : c ≤ M) (i : Fin K) (j : ZMod c) (u : ℕ) :
    ((catalog n (replicaOrder v)).extended
      (qualified (Bounds.binary Q) Q q w hc (points Q n (replicaOrder v) hN) i j)
      (filter_pos (Bounds.binary Q) Q q K w M) u).net =
    if u < rows (P:=P) n (slots v Q) then
      qualifiedAt (Bounds.binary Q) Q q w (rows (P:=P) n (slots v Q)) i j u
    else Network.fixed _ 0 := by
  rw [← rows_eq v h,Directory.extended]
  split
  · simp only [qualified,qualifiedNet,qualifiedAt,pointNet,wordTest,points_bits,
      Equiv.apply_symm_apply]
  rfl

end CoulombDynamics.Workspace.Borrow.Lookup
