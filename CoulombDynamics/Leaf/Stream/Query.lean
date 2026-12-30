module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Addressed
public import CoulombDynamics.Uniform.Control

/-!
# Streaming the address preparation and a single time-controlled call
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Leaf.Query

open Execution Workspace

set_option synthInstance.maxSize 2048

variable {D A W : Type} {b n r d : ℕ}

def addressedWalk [Fintype W] [Address W] {p : Code (((D ⊕ Fin b) ⊕ W) ⊕ A)}
    (x : Uniform.Walk n r d p) :
    Uniform.Walk n (r+2*Fintype.card W+4) (d+2) (addressed p) := by
  let y := Uniform.Walk.leaf n (show (prepare ((D ⊕ Fin b) ⊕ A) W).length ≤
    Fintype.card W by simp [prepare])
  let z := (y.append (x.embed (exchangeLast _ _ _).toEmbedding)).append y.adjoint
  exact ((z.embed (Equiv.sumAssoc _ _ _).toEmbedding).embed
    (Equiv.sumAssoc _ _ _).toEmbedding).mono le_rfl (by omega) (by omega)

variable {p : Code (Cell D A b)}

def timedWalk (x : Uniform.Walk n r d p) :
    Uniform.Walk n (r+2*b+4) (d+2) (timed p) := by
  let w := Uniform.Walk.leaf n (show (copy D A b).length ≤ b by simp [copy])
  exact ((w.append (x.embed Function.Embedding.inr)).append w.adjoint).mono
    le_rfl (by omega) (by omega)

def controlledWalk (x : Uniform.Walk n r d p) :
    Uniform.Walk n ((r+2*b+4)*5) (d+2) (controlled p) :=
  (((timedWalk x).control 1).embed (Equiv.sumComm _ Unit).toEmbedding).embed
    (Equiv.sumAssoc _ _ _).symm.toEmbedding

def viaNetwork {I O R : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (f : Network I O) {q : Code (O ⊕ R)} (x : Uniform.Walk n r d q) {v : ℕ}
    (hf : f.cost ≤ v) : Uniform.Walk n (2*v+r+4) (d+2) (f.conditional q) := by
  let u := (Uniform.Walk.leaf n (show f.body.length ≤ v from hf)).embed
    (Network.judge (D := R))
  exact ((u.append (x.embed Network.applyTo)).append u.adjoint).mono
    le_rfl (by omega) (by omega)

variable [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]

def stepWork (k b r : ℕ) := 2*Sampling.stepCost k b+(r+2*b+4)*5+4

def stepWalk (x : Uniform.Walk n r d p) {k : ℕ} (i : Fin (k+1)) (c : ℕ) :
    Uniform.Walk n (stepWork k b r) (d+4) (step p i c).code :=
  viaNetwork (Sampling.step k b c i) (controlledWalk x)
    ((Network.cost_le _).trans (Sampling.size_step _ _ _ _))

end CoulombDynamics.Leaf.Query
