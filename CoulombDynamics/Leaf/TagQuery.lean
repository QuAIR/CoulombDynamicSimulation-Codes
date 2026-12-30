module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.TagWalk
public import CoulombDynamics.Leaf.LabelQuery
public import CoulombDynamics.Leaf.Stream.Query

/-!
# Streaming labelled address and time controls

Only the small address preparation, timer copy and conditional network
are emitted as flat leaves. The variable query retains all its loops.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Query

open Matrix
open scoped Matrix.Norms.L2Operator

open Execution Workspace

set_option synthInstance.maxSize 2048

variable {D A W : Type} {b n r d t : ℕ}

def addressedTag [Fintype W] [Address W] {p : Code (((D ⊕ Fin b) ⊕ W) ⊕ A)}
    (x : TagWalk n r d t p) (ht : 1 ≤ t) :
    TagWalk n (r+2*Fintype.card W+4) (d+2) t (addressed p) := by
  let y := TagWalk.leaf n (show (prepare ((D ⊕ Fin b) ⊕ A) W).length ≤
    Fintype.card W by simp [prepare]) (((hadamard_labelled W).mono ht).onWires _)
  let z := (y.append (x.embed (exchangeLast _ _ _).toEmbedding)).append y.adjoint
  exact ((z.embed (Equiv.sumAssoc _ _ _).toEmbedding).embed
    (Equiv.sumAssoc _ _ _).toEmbedding).mono le_rfl (by omega) (by omega)

variable {p : Code (Cell D A b)}

def timedTag (x : TagWalk n r d t p) (ht : 1 ≤ t) :
    TagWalk n (r+2*b+4) (d+2) t (timed p) := by
  let y := TagWalk.leaf n (show (copy D A b).length ≤ b by simp [copy])
    (((load_labelled _).mono ht).onWires _)
  exact ((y.append (x.embed Function.Embedding.inr)).append y.adjoint).mono
    le_rfl (by omega) (by omega)

def controlledTag (x : TagWalk n r d t p) (ht : 1 ≤ t) :
    TagWalk n ((r+2*b+4)*5) (d+2) (t+1) (controlled p) :=
  (((timedTag x ht).control 1).embed (Equiv.sumComm _ Unit).toEmbedding).embed
    (Equiv.sumAssoc _ _ _).symm.toEmbedding

def viaNetworkTag {I O R : Type} [Fintype I] [Address I] [Fintype O] [Address O]
    [DecidableEq I] [DecidableEq O] (f : Network I O) {q : Code (O ⊕ R)}
    (x : TagWalk n r d t q) (ht : 1 ≤ t) {v : ℕ} (hf : f.cost ≤ v) :
    TagWalk n (2*v+r+4) (d+2) t (f.conditional q) := by
  let u := (TagWalk.leaf n (show f.body.length ≤ v from hf) (f.labelled.mono ht)).embed
    (Network.judge (D := R))
  exact ((u.append (x.embed Network.applyTo)).append u.adjoint).mono
    le_rfl (by omega) (by omega)

variable [Fintype D] [Address D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]

def stepTag (x : TagWalk n r d t p) (ht : 1 ≤ t) {k : ℕ} (i : Fin (k+1)) (c : ℕ) :
    TagWalk n (stepWork k b r) (d+4) (t+1) (step p i c).code :=
  viaNetworkTag (Sampling.step k b c i) (controlledTag x ht) (Nat.succ_pos _)
    ((Network.cost_le _).trans (Sampling.size_step _ _ _ _))

end CoulombDynamics.Leaf.Query
