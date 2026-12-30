module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.ControlCost
public import CoulombDynamics.Workspace.Printable

/-!
# Printable path queries and time controls

The only query-specific pulse parameters are multiples of a dyadic
step. Uniform preparation uses a fixed probability of one half. Each
additional coherent control costs at most one extra bit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace
open Function.Embedding
set_option synthInstance.maxSize 2048

theorem hadamard_printable (W : Type) [Fintype W] [Address W] : Code.Printable 1 (hadamardAll W) := by
  have h : Pulse.Printable 1 Borrow.hadamard := by
    have ht : Uniform.Height 1 2 := by
      simpa using Uniform.Height.of_nat (w:=1) 2 (by decide)
    exact ⟨(Uniform.Height.one 0).div ht,Execution.Scaled.pi _⟩
  intro i hi
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
  exact h

theorem Scheme.printable {I : Type} [Fintype I] [Address I] [DecidableEq I] {b : ℕ} (p : Scheme I b)
    (s : ℕ) (r : I → Bool) : Code.Printable (s+b+1) (p.check s r).circuit := by
  have hu := p.angle.kick_printable
    ((signedPhase_printable b (binary_step s)).mono (Nat.le_succ _)) (Nat.succ_pos _)
  exact (hu.onWires _).append (((Partial.circuit_printable _ _ _).mono (Nat.succ_pos _)).onWires _)

namespace Query

variable {D A W : Type} {b w : ℕ}

theorem addressed_printable [Fintype W] [Address W] {p : Code (((D ⊕ Fin b) ⊕ W) ⊕ A)}
    (h : Code.Printable w p) (hw : 1 ≤ w) :
    Code.Printable w (addressed p) := by
  have ha : Code.Printable w (prepare ((D ⊕ Fin b) ⊕ A) W) :=
    ((hadamard_printable W).mono hw).onWires _
  exact (((ha.append (h.onWires _)).append ha.inverse).onWires _).onWires _

variable {p : Code (Cell D A b)}

theorem timed_printable (h : Code.Printable w p) (hw : 1 ≤ w) :
    Code.Printable w (timed p) := by
  have hc : Code.Printable w (copy D A b) := ((load_printable _).mono hw).onWires _
  exact (hc.append (h.onWires _)).append hc.inverse

theorem controlled_printable (h : Code.Printable w p) (hw : 1 ≤ w) :
    Code.Printable (w+1) (controlled p) :=
  (((timed_printable h hw).control 1).onWires _).onWires _

variable [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]

theorem step_printable (h : Code.Printable w p) (hw : 1 ≤ w) {k : ℕ}
    (i : Fin (k+1)) (c : ℕ) : Code.Printable (w+1) (step p i c).code :=
  (Sampling.step k b c i).conditional_printable (controlled_printable h hw) (Nat.succ_pos _)

end Query
end CoulombDynamics.Leaf
