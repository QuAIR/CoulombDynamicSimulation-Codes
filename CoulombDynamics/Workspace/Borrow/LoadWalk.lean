module

public import CoulombDynamics.Workspace.Borrow.LoadedCall
public import CoulombDynamics.Workspace.Borrow.BlockWalk

/-!
# A stream for loading and returning the selected records

The descriptor passes cost one bounded Boolean block per bit or per
candidate, independently of the original number of particles.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Loader

open Execution Function.Embedding CoulombDynamics.Uniform CoulombDynamics.Partition
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 400000

variable {n S w m g t l a d : ℕ} {σ X R : Type} [Fintype σ] [Fintype X] [DecidableEq X]

def fillRate (l w : ℕ) := (13+17*w+1)*((4*l+2+5)+2)

def fillWalk (f : Guide S w → Routing.Guard X l) :
    Walk S (fillRate l w) 1 (fill f) :=
  (Walk.scan ((13+17*w)*S) (fillOne f) (fun i => (f i).control_length [.one i notPulse])
    (by rw [Fintype.card_prod,Fintype.card_fin,info_count,Nat.mul_comm])).scale le_rfl

def patchRate (w c : ℕ) := (3+1)*((4*rowCost w+2+5*(3*c))+2)

def patchWalk (n S w m g : ℕ) :
    Walk S (patchRate w (Fintype.card (RecordWires m g))) 1
      ((placement n S).circuit (rowTest w) (RecordWires m g)) :=
  let f := (placement n S).switch (rowTest w) (RecordWires m g)
  have hh (i : Candidates n S) :
      (f i).length ≤ 4*rowCost w+2+5*(3*Fintype.card (RecordWires m g)) := by
    refine ((rowTest w i).control_length _).trans ?_
    rw [Code.length_onWires]
    gcongr
    exact Routing.swapRows_length _
  (Walk.scan _ f hh (candidates_bound n S)).scale le_rfl

def loaderRate (B t l w c : ℕ) :=
  Block.streamRate t w (13+17*w) B + fillRate l w + 1 + patchRate w c + 1

variable [NeZero S] (order : σ ≃ Fin (Fintype.card σ)) (src : σ → Bits (Window.Position w))
    (s : Packed n σ → Routing.Guard X t) (f : Guide S w → Routing.Guard X l)
    (ht : 1 ≤ t) (B : ℕ)

def circuitWalk (m g : ℕ) (R : Type) (hS : S ≤ 2^w) :
    Walk S (loaderRate B t l w (Fintype.card (RecordWires m g))) 20
      (circuit order src s f ht B m g R) :=
  let p := Block.streamWalk (original (consecutive n σ) src (catalog n order)) []
    ((catalog n order).scan s ht S B) hS (B:=B) (by simp [Directory.scan])
  ((((p.embed (atInfo inl)).append ((fillWalk f).embed (atInfo (inl.trans inr)))).append
      ((patchWalk n S w m g).embed (atPatch (inr.trans inr))))).mono le_rfl
      (by rw [info_count]; exact le_rfl) (by decide)

def invokeRate (B t l w c a : ℕ) := 2*loaderRate B t l w c+a+2

def invokeWalk (hS : S ≤ 2^w) {q : Program (Window.Array S w m g ⊕ R)} (x : Walk S a d q) :
    Walk S (invokeRate B t l w (Fintype.card (RecordWires m g)) a) (d+22)
      (invoke order src s f ht B q) :=
  ((circuitWalk order src s f ht B m g R hS).compile.surround
    (x.onWires worker)).mono le_rfl le_rfl (by omega)

end CoulombDynamics.Workspace.Borrow.Loader
