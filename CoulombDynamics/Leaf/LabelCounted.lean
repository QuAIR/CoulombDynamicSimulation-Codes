module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.LabelQuery

/-!
# Generating the pulse labels for repeated calls

Advancing the counter is a fixed-width Boolean operation. No nested
control is added when one query follows another, so the pulse width
does not increase with the number of time slots.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace
open Function.Embedding
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

namespace Layout

variable {D A S : Type} [Fintype D] [Address D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
  [Fintype S] [Address S] [DecidableEq S] {p b w : ℕ} {Q : Code (Query.Cell D A b)}
  (h : Code.Labelled w Q) (hw : 1 ≤ w)

def advance_labelled (D S : Type) [Fintype D] [Address D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (p b c : ℕ) : Code.Labelled 2 (advance D S p b c).code :=
  by
    simp only [advance, Exact.byColumns, tickCode]
    exact (Workspace.Counter.increment_labelled S (countBits p)).onWires (tickWires D S p b c _)

def step_labelled (i : Fin (p+1)) (c : ℕ) :
    Code.Labelled (w+1) (step Q i c).code :=
  (Query.step_labelled h hw i c).onWires
    (Exact.insert (stepWires D (Fin b ⊕ A) p b c) (Query.step Q i c).Work)

def counted_labelled (c : ℕ) (l : List (Fin (p+1))) :
    Code.Labelled (w+1) (counted Q c l).code := by
  induction l with
  | nil =>
    rw [counted]
    exact .nil
  | cons i l ih =>
    have hu := (advance_labelled D (Fin b ⊕ A) p b c).mono (Nat.succ_le_succ hw)
    rw [counted]
    exact (((ih.onWires (Exact.spread _ inr)).append
      ((step_labelled h hw i c).onWires (Exact.spread _ inl))).onWires
      (Exact.spread _ inr)).append (hu.onWires (Exact.spread _ inl))

def compressed_labelled (c : ℕ) (l : List (Fin (p+1))) :
    Code.Labelled (w+1) (compressed Q c l).code := by
  cases l with
  | nil =>
    rw [compressed]
    exact .nil
  | cons i l =>
    rw [compressed]
    exact ((counted_labelled h hw c l).onWires (Exact.spread _ inr)).append
      ((step_labelled h hw i c).onWires (Exact.spread _ inl))

def all_labelled (c p : ℕ) :
    Code.Labelled (w+1) (allCalls Q c p).code :=
  compressed_labelled h hw c (List.ofFn (id : Fin (p+1) → Fin (p+1)))

end Layout
end CoulombDynamics.Leaf
