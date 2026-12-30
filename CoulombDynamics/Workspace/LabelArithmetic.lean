module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Partial
public import CoulombDynamics.Workspace.PhaseWord
public import CoulombDynamics.Workspace.Enable
public import CoulombDynamics.Workspace.Counter
public import CoulombDynamics.Workspace.Borrow.PrintBits

/-!
# Integer instructions of reversible networks and their controls
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution

variable {I O D : Type} {w t : ℕ}

namespace Network

variable [Fintype I] [Address I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]

def inPlace_labelled (p q : Network I I) : Code.Labelled 1 (inPlace p q) :=
  (((p.xorOut_labelled.onWires _).append ((q.xorOut_labelled.inverse.onWires _).onWires _)).append
    ((load_labelled _).onWires _)).append (load_labelled _).inverse

def kick_labelled (p : Network I O) {q : Code O} (h : Code.Labelled w q) (hw : 1 ≤ w) :
    Code.Labelled w (p.kick q) :=
  ((p.labelled.mono hw).append (h.onWires _)).append (p.labelled.mono hw).inverse

def conditional_labelled (p : Network I O) {q : Code (O ⊕ D)} (h : Code.Labelled w q)
    (hw : 1 ≤ w) : Code.Labelled w (p.conditional q) :=
  (((p.labelled.mono hw).onWires _).append (h.onWires _)).append
    ((p.labelled.mono hw).onWires _).inverse

def enable_labelled (p : Network I Unit) (s : Bit) {q : Code D} (h : Code.Labelled w q) :
    Code.Labelled (w+1) (p.enable s q) :=
  p.conditional_labelled ((h.control s).onWires _) (Nat.succ_pos _)

end Network

def Partial.circuit_labelled [Fintype I] [Address I] [DecidableEq I] (f g : Network I I)
    (u : Network I Unit) : Code.Labelled 1 (circuit f g u) :=
  Network.inPlace_labelled _ _

namespace Borrow

def scan_labelled (a : Word w) (i : ℕ) : Code.Labelled 1 (scan a i) := by
  induction i with
  | zero => exact .cons (Pulse.Label.flip _) .nil
  | succ i ih =>
    rw [scan]
    apply ih.append
    split
    · exact twoBit_labelled _ _ _ _ _ _ _ _
    · exact .nil

def onEqual_labelled {q : Code D} (h : Code.Labelled t q) (a : Word w) :
    Code.Labelled (t+1) (onEqual q a) := by
  let hs := (scan_labelled a w).mono (Nat.succ_pos t)
  exact ((hs.onWires _).append (atBit_labelled _ _ h)).append (hs.inverse.onWires _)

end Borrow

namespace Counter

open Borrow

def unlessZero_labelled {q : Code D} (h : Code.Labelled t q) (k : ℕ) :
    Code.Labelled (t+1) (unlessZero q k) :=
  ((h.mono (Nat.le_succ _)).onWires _).append (onEqual_labelled h.inverse _)

def gated_labelled (S : Type) [Fintype S] [Address S] {q : Code (D ⊕ I)} (h : Code.Labelled t q) :
    Code.Labelled (t+1) (gated S q) := (unlessZero_labelled h _).onWires _

def increment_labelled (S : Type) [Fintype S] [Address S] [DecidableEq S] (w : ℕ) :
    Code.Labelled 2 (increment S w) := gated_labelled _ (Network.inPlace_labelled _ _)

end Counter

end CoulombDynamics.Workspace
