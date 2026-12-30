module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.BlockWalk
public import CoulombDynamics.Workspace.Routing.LabelPartition
public import CoulombDynamics.Uniform.Stream.TaggedIndex

/-!
# Labels for interval descriptors and their positional shifts

Each loop evaluates its own block and row. The reverse path uses
the identical addresses with the inverse numerical descriptions.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution CoulombDynamics.Uniform Routing.Passes
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 550000

variable {n m w B : ℕ} {X Y I : Type} [Fintype I] [Address I] [Fintype X] [DecidableEq X]

def literal_labelled (v : Bits I) : Code.Labelled 1 (literal v) :=
  (load_labelled _).onWires _

namespace Block

variable (d : Y → Bits I) (b : Block n X m Y)

def paintMarked : Annotated 2 (paintWalk d b).code :=
  Annotated.scanAt (r:=4*m+2+5*Fintype.card I) n (insertAt d b) (fun i => by
    refine ((b.test i).control_length _).trans_eq ?_
    rw [Code.length_onWires,literal,Code.length_onWires,load_length]) (by simp)
    (fun i => (b.test i).control_labelled ((literal_labelled (d (b.item i))).onWires _))

def compactMarked (h : n ≤ 2^w) : Annotated 2 (compactWalk d b h).code :=
  let p := (divide_annotated b.test w I h).embed sortAt
  (p.adjoint.append ((paintMarked d b).embed paintAt)).append p

variable [NeZero n] (l t : List (Block n X m Y))

def alignMarked (I : Type) [Fintype I] [Address I] (w : ℕ) (hl : l.length ≤ B) :
    Annotated 2 (alignWalk l I w hl).code :=
  let u := count_annotated (n:=B*n) w (testAt l) (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hl)
  (u.embed onCount).append ((shift_annotated (readShift (w:=w)) n I).embed onSlide)

def insertMarked (h : n ≤ 2^w) (hl : l.length ≤ B) :
    Annotated 2 (insertWalk d b l h hl).code :=
  let a := alignMarked l I w hl
  (a.append ((compactMarked d b h).embed onCompact)).append a.adjoint

def streamMarked (h : n ≤ 2^w) (hl : l.length+t.length ≤ B) :
    Annotated 2 (streamWalk d l t h hl).code :=
  let ht (i : Fin t.length) : (l ++ t.take i.val).length ≤ B := by
    rw [List.length_append,List.length_take]
    omega
  Annotated.loop (n:=t.length)
    (f:=fun i => (insertWalk d (t.get i) _ h (ht i)).code)
    (fun i => insertMarked d (t.get i) _ h (ht i))

end Block
end CoulombDynamics.Workspace.Borrow
