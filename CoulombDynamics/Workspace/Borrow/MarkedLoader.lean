module

public import CoulombDynamics.Uniform.Stream.TaggedIndex
public import CoulombDynamics.Workspace.Borrow.LoadWalk
public import CoulombDynamics.Workspace.Borrow.MarkedBlock

/-!
# Numerical descriptions for each loading and unloading pass
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Loader

open Execution Function.Embedding CoulombDynamics.Uniform CoulombDynamics.Partition
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 600000

variable {n S w m g t l a d c : ℕ} {σ X R : Type} [Fintype σ] [Fintype X] [DecidableEq X]

def fillMarked (f : Guide S w → Routing.Guard X l) :
    Annotated 2 (fillWalk f).code :=
  Annotated.scanAt ((13+17*w)*S) (fillOne f) (fun i => (f i).control_length [.one i notPulse])
    (by rw [Fintype.card_prod,Fintype.card_fin,info_count,Nat.mul_comm])
    (fun i => (f i).control_labelled (.cons (Pulse.Label.flip 1) .nil))

def patchMarked (n S w m g : ℕ) : Annotated 2 (patchWalk n S w m g).code :=
  let f := (placement n S).switch (rowTest w) (RecordWires m g)
  have hh (i : Candidates n S) :
      (f i).length ≤ 4*rowCost w+2+5*(3*Fintype.card (RecordWires m g)) := by
    refine ((rowTest w i).control_length _).trans ?_
    rw [Code.length_onWires]
    gcongr
    exact Routing.swapRows_length _
  Annotated.scanAt _ f hh (candidates_bound n S)
    (fun i => (rowTest w i).control_labelled ((Routing.swapRows_labelled _).onWires _))

variable [NeZero S] (order : σ ≃ Fin (Fintype.card σ)) (src : σ → Bits (Window.Position w))
    (s : Packed n σ → Routing.Guard X t) (f : Guide S w → Routing.Guard X l)
    (ht : 1 ≤ t) (B : ℕ)

def circuitMarked (m g : ℕ) (R : Type) (hS : S ≤ 2^w) :
    Annotated 2 (circuitWalk order src s f ht B m g R hS).code :=
  let p := Block.streamMarked (original (consecutive n σ) src (catalog n order)) []
    ((catalog n order).scan s ht S B) hS (B:=B) (by simp [Directory.scan])
  ((p.embed (atInfo inl)).append ((fillMarked f).embed (atInfo (inl.trans inr)))).append
    ((patchMarked n S w m g).embed (atPatch (inr.trans inr)))

def invokeMarked (hS : S ≤ 2^w) {q : Program (Window.Array S w m g ⊕ R)}
    (x : Walk S a d q) (hc : 2 ≤ c) (y : Marked c x.code) :
    Marked c (invokeWalk order src s f ht B hS x).code :=
  ((circuitMarked order src s f ht B m g R hS).compile.mono hc).surround (y.onWires worker)

end CoulombDynamics.Workspace.Borrow.Loader
