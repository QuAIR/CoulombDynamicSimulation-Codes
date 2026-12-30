module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Stream
public import CoulombDynamics.Workspace.Routing.PartitionWalk

/-!
# Streaming the block metadata with constant nesting depth

The block number and the preceding-block count are classical cursors.
Per-address loads are local. The shift stream and both partition streams
are charged separately from the loops over blocks.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Block

open Execution CoulombDynamics.Uniform Routing.Passes
set_option synthInstance.maxSize 16384

variable {n m w B : ℕ} {X Y I : Type} [Fintype I] [Address I] [Fintype X] [DecidableEq X]
  (d : Y → Bits I) (b : Block n X m Y)

def paintRate (m c : ℕ) := (4*m+2+5*c)+2

def paintWalk : Walk n (paintRate m (Fintype.card I)) 1 (paint d b) :=
  Walk.scan n (insertAt d b) (fun i => by
    refine ((b.test i).control_length _).trans_eq ?_
    rw [Code.length_onWires,literal,Code.length_onWires,load_length]) (by simp)

def compactRate (m w c : ℕ) := 2*partitionRate m w c + paintRate m c + 2

def compactWalk (h : n ≤ 2^w) :
    Walk n (compactRate m w (Fintype.card I)) 15 (compact d b w) :=
  let p := (divide b.test w I h).embed sortAt
  ((p.adjoint.append ((paintWalk d b).embed paintAt)).append p).mono le_rfl
    (by unfold compactRate; omega) (by decide)

variable [NeZero n] (l t : List (Block n X m Y))

def alignRate (m w c B : ℕ) := (B+1)*countRate m w + shiftRate 1 w c + 1

def alignWalk (I : Type) [Fintype I] [Address I] (w : ℕ) (hl : l.length ≤ B) :
    Walk n (alignRate m w (Fintype.card I) B) 6 (align l I w) :=
  let u := count (n:=B*n) w (testAt l) (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hl)
  (((u.scale le_rfl).embed onCount).append
    ((shift (readShift (w:=w)) n I).embed onSlide)).mono le_rfl le_rfl (by decide)

def insertRate (m w c B : ℕ) := 2*alignRate m w c B + compactRate m w c + 2

def insertWalk (h : n ≤ 2^w) (hl : l.length ≤ B) :
    Walk n (insertRate m w (Fintype.card I) B) 17 (insert d l b w) :=
  let a := alignWalk l I w hl
  ((a.append ((compactWalk d b h).embed onCompact)).append a.adjoint).mono
    le_rfl (by unfold insertRate; omega) (by decide)

theorem stream_eq (w : ℕ) :
    stream d w l t = (List.finRange t.length).flatMap (fun i =>
      insert d (l ++ t.take i.val) (t.get i) w) := by
  induction t generalizing l with
  | nil => rfl
  | cons b t ih =>
    rw [stream,ih]
    simp only [List.length_cons,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
      List.get_cons_zero,List.get_cons_succ',Fin.val_zero,Fin.val_succ,List.take_zero,
      List.append_nil,List.take_succ_cons,List.append_assoc,List.singleton_append]

def streamRate (m w c B : ℕ) := B * insertRate m w c B + 1

def streamWalk (h : n ≤ 2^w) (hl : l.length+t.length ≤ B) :
    Walk n (streamRate m w (Fintype.card I) B) 18 (stream d w l t) :=
  let calls := Walk.loop (n:=n) (r:=insertRate m w (Fintype.card I) B)
    (f:=fun i : Fin t.length => insert d (l ++ t.take i.val) (t.get i) w)
    (fun i => insertWalk d (t.get i) _ h (by rw [List.length_append,List.length_take]; omega))
  (calls.cast (stream_eq d l t w).symm).mono le_rfl
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))) le_rfl

end CoulombDynamics.Workspace.Borrow.Block
