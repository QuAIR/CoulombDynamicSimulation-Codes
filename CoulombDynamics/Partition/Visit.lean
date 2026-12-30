module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.PaceArrays
public import CoulombDynamics.Partition.ReadInto
public import CoulombDynamics.Partition.Placed
public import CoulombDynamics.Partition.RecoveryList
public import CoulombDynamics.Partition.Allocate

/-!
# Separate local burst and global visit accounting through reversible calls
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Workspace Workspace.Routing Execution CoulombDynamics.Uniform
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {D E X α : Type} {s t v w r k n b : ℕ}

/-- The burst bound and stack bound are kept separate from node visits.
In particular, serializing sibling calls adds their visits, while the
stack only grows by one level. -/
structure Visit (s v : ℕ) (p : Program D) where
  code : Stream (Gate D)
  emit : code.emit = p
  bound : code.Bound s s v

namespace Visit

variable {p q : Program D}

def lift (x : Visit s v p) (hs : s ≤ t) (hv : v ≤ w) : Visit t w p :=
  ⟨x.code,x.emit,x.bound.mono hs hs hv⟩

def fromWalk (x : Walk n s t p) (hn : 0 < n) : Visit (s+t) (n*(2*s)) p := by
  refine ⟨x.code,x.emit,x.bound.mono (by omega) (by omega) ?_⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

def asWalk (x : Visit s v p) (hs : s ≤ r) (hv : v ≤ (n+1)*r) : Walk n r r p :=
  ⟨x.code,x.emit,x.bound.mono hs hs hv⟩

def onWires (x : Visit s v p) (e : D ↪ E) : Visit s v (Program.onWires e p) where
  code := x.code.map (Gate.map e)
  emit := by rw [Stream.emit_map,x.emit]; rfl
  bound := x.bound.map _

def inverse (x : Visit s v p) : Visit s v (Program.inverse p) where
  code := x.code.reverse.map Gate.inverse
  emit := by rw [Stream.emit_map,Stream.emit_reverse,x.emit]; rfl
  bound := x.bound.reverse.map _

def append (x : Visit s v p) (y : Visit t w q) :
    Visit (max s t + 1) (v+w+1) (p++q) where
  code := x.code.append y.code
  emit := by rw [Stream.emit_append,x.emit,y.emit]
  bound := ((x.bound.mono (le_max_left s t) (le_max_left s t) le_rfl).append
    (y.bound.mono (le_max_right s t) (le_max_right s t) le_rfl)).mono (Nat.le_succ _) le_rfl le_rfl

def quick (x : Visit s v p) : Visit s v (Procedure.quick p).program :=
  x.onWires Function.Embedding.inl

def allocate [Fintype X] [Address X] [DecidableEq X] {p : Procedure (D ⊕ X)} (x : Visit s v p.program) :
    Visit s v p.allocate.program := x.onWires (Equiv.sumAssoc _ _ _).toEmbedding

def place {p : Procedure D} (x : Visit s v p.program) (f : D ↪ E) :
    Visit s v (Procedure.place f p).program := x.onWires (Procedure.placement f p)

def serial {p q : Procedure D} (x : Visit s v p.program) (y : Visit t w q.program) :
    Visit (max s t + 1) (v+w+1) (p.serial q).program :=
  (x.onWires (Procedure.wires Function.Embedding.inl)).append
    (y.onWires (Procedure.wires Function.Embedding.inr))

def bracket {p q : Procedure D} (x : Visit s v p.program) (y : Visit t w q.program) :
    Visit (max s t + 2) (2*v+w+2) (p.bracket q).program :=
  (((x.onWires (Procedure.wires Function.Embedding.inl)).append
    (y.onWires (Procedure.wires Function.Embedding.inr))).append
      (x.onWires (Procedure.wires Function.Embedding.inl)).inverse).lift (by omega) (by omega)

def finish {p : Procedure D} (x : Visit s v p.program) (y : Visit t w q) :
    Visit (max s t + 1) (v+w+1) (p.finish q).program :=
  x.append (y.onWires Function.Embedding.inl).inverse

def recovery {a b c d : Program D} {p q : Procedure D} {i j : ℕ}
    (xa : Visit i j a) (xb : Visit i j b) (xc : Visit i j c) (xd : Visit i j d)
    (x : Visit s v p.program) (y : Visit t w q.program) :
    Visit (max i (max s t)+6) (4*j+2*v+w+6) (Procedure.recovery a b c d p q).program := by
  let z : Visit t w q.reverse.program := y.inverse
  exact ((((((xa.quick.serial x).serial xb.quick).serial z).serial xc.quick).serial x).finish xd).lift
    (by omega) (by omega)

def readInto {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]
    {p : Network I O} (x : Pace n s p) (f : (I ⊕ O) ↪ D)
    (hc : Fintype.card O ≤ n*b) (hn : 0 < n) :
    Visit ((s+(b+1)*3+1+s+1)+(s+3)) (n*(2*(s+(b+1)*3+1+s+1)))
      (Procedure.readInto p f).program :=
  fromWalk ((x.clean hc).compile.onWires (Procedure.probe f)) hn

end Visit

end CoulombDynamics.Partition
