module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.ExchangeBank

/-!
# Partial scatter in place, with the transcript erased

At a matched address the two payloads are exchanged. Rejected rows
retain their payloads. The input keys need not be distinct.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Exchange

open Workspace Workspace.Routing Workspace.Borrow Execution
set_option synthInstance.maxSize 2048

variable {k w : ℕ} {I : Type}

def stage (k w : ℕ) (I : Type) [Fintype I] [Address I] (right : Bool) : Code (Wires k w I) :=
  keyCode k w I ++ Code.onWires (transfer right) (swapRows (Payload k I)) ++ both k w I

def apply (k w : ℕ) (I : Type) [Fintype I] [Address I] : Code (Wires k w I) :=
  stage k w I false ++ Code.onWires bridge (swapRows (Payload k I)) ++
    Code.inverse (stage k w I true)

variable [Fintype I] [Address I] [DecidableEq I]

theorem start (x : Rows (k+1) ℕ) (hx : ∀ i, x i < 2^(w+1)) (y : Rows (k+1) (Bits I)) :
    Moves (stage k w I false) (input w x y) (sorted w x (y ∘ (rank (stableKey x)).symm) 0) :=
  ((key_moves w x y).append (transfer_moves w x y false)).append (both_moves x hx y 0)

theorem finish (x : Rows (k+1) ℕ) (hx : ∀ i, x i < 2^(w+1)) (y : Rows (k+1) (Bits I)) :
    Moves (stage k w I true) (input w x y)
      (sorted w x 0 (y ∘ (rank (stableKey (toggle ∘ x))).symm)) :=
  ((key_moves w x y).append (transfer_moves w x y true)).append (both_moves x hx 0 y)

theorem moves (x : Rows (k+1) ℕ) (hx : ∀ i, x i < 2^(w+1)) (y : Rows (k+1) (Bits I)) :
    Moves (apply k w I) (input w x y) (input w x (y ∘ perm x)) := by
  have h := (finish x hx (y ∘ perm x)).inverse
  have he : (y ∘ perm x) ∘ (rank (stableKey (toggle ∘ x))).symm =
      y ∘ (rank (stableKey x)).symm := by funext; simp [perm]
  rw [he] at h
  exact ((start x hx y).append (bridge_moves w x _ 0)).append h

end CoulombDynamics.Partition.Exchange
