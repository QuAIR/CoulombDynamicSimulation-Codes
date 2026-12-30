module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Partial
public import CoulombDynamics.Workspace.PhaseWord
public import CoulombDynamics.Workspace.Enable
public import CoulombDynamics.Workspace.Counter
public import CoulombDynamics.Workspace.Borrow.PrintBits

/-!
# Printing reversible Boolean networks and their controls
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution

variable {I O D : Type} {w t : ℕ}

namespace Network

variable [Fintype I] [Address I] [DecidableEq I] [Fintype O] [DecidableEq O]

theorem inPlace_printable (p q : Network I I) : Code.Printable 1 (inPlace p q) :=
  (((p.xorOut_printable.onWires _).append ((q.xorOut_printable.inverse.onWires _).onWires _)).append
    ((load_printable _).onWires _)).append (load_printable _).inverse

omit [Address I] in
theorem kick_printable (p : Network I O) {q : Code O} (h : Code.Printable w q) (hw : 1 ≤ w) :
    Code.Printable w (p.kick q) :=
  ((p.printable.mono hw).append (h.onWires _)).append (p.printable.mono hw).inverse

omit [Address I] in
theorem conditional_printable (p : Network I O) {q : Code (O ⊕ D)} (h : Code.Printable w q)
    (hw : 1 ≤ w) : Code.Printable w (p.conditional q) :=
  (((p.printable.mono hw).onWires _).append (h.onWires _)).append
    ((p.printable.mono hw).onWires _).inverse

omit [Address I] in
theorem enable_printable (p : Network I Unit) (s : Bit) {q : Code D} (h : Code.Printable w q) :
    Code.Printable (w+1) (p.enable s q) :=
  p.conditional_printable ((h.control s).onWires _) (Nat.succ_pos _)

end Network

theorem Partial.circuit_printable [Fintype I] [Address I] [DecidableEq I] (f g : Network I I)
    (u : Network I Unit) : Code.Printable 1 (circuit f g u) :=
  Network.inPlace_printable _ _

namespace Borrow

theorem scan_printable (a : Word w) (i : ℕ) : Code.Printable 1 (scan a i) := by
  induction i with
  | zero => exact .cons (Pulse.Printable.flip _) .nil
  | succ i ih =>
    rw [scan]
    apply ih.append
    split
    · exact twoBit_printable _ _ _ _ _ _ _ _
    · exact .nil

theorem onEqual_printable {q : Code D} (h : Code.Printable t q) (a : Word w) :
    Code.Printable (t+1) (onEqual q a) := by
  have hs := (scan_printable a w).mono (Nat.succ_pos t)
  exact ((hs.onWires _).append (atBit_printable _ _ h)).append (hs.inverse.onWires _)

end Borrow

namespace Counter

open Borrow

theorem unlessZero_printable {q : Code D} (h : Code.Printable t q) (k : ℕ) :
    Code.Printable (t+1) (unlessZero q k) :=
  ((h.mono (Nat.le_succ _)).onWires _).append (onEqual_printable h.inverse _)

theorem gated_printable (S : Type) [Fintype S] [Address S] {q : Code (D ⊕ I)} (h : Code.Printable t q) :
    Code.Printable (t+1) (gated S q) := (unlessZero_printable h _).onWires _

theorem increment_printable (S : Type) [Fintype S] [Address S] [DecidableEq S] (w : ℕ) :
    Code.Printable 2 (increment S w) := gated_printable _ (Network.inPlace_printable _ _)

end Counter

end CoulombDynamics.Workspace
