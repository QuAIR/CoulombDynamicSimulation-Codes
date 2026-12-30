module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.LabelCounted

/-!
# Sources for preparation, rejection and coherent recovery

The two amplitude-amplification reflections introduce no fine phase
rotation. Their parameters, and those of the Hadamard layer, are fixed.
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

namespace Layout

variable {D A S : Type} [Fintype D] [Address D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
  [Fintype S] [Address S] [DecidableEq S] {p b w : ℕ} {Q : Code (Query.Cell D A b)}
  (h : Code.Labelled w Q) (hw : 1 ≤ w)

def rejection_labelled (D S : Type) [Fintype D] [Address D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (p b c : ℕ) : Code.Labelled 1 (rejection D S p b c).code := by
  have hf : Code.Labelled 0 flip := .cons (Pulse.Label.flip _) .nil
  have ht : Code.Labelled 1 (bitTest p b c).code :=
    (Sampling.reject p b c).enable_labelled 1 hf
  exact ht.onWires (Exact.insert (flagWires D S p b c) _)

def uniform_labelled (D S : Type) [Fintype D] [Address D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (p b c : ℕ) : Code.Labelled 1 (uniform D S p b c).code :=
  ((hadamard_labelled (Grid.CoinWires p b c)).onWires (inl (β:=Empty))).onWires
    (Exact.insert (coinWires D S p b c) _)

def positive_labelled (D S : Type) [Fintype D] [Address D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (p b c : ℕ) : Code.Labelled 1 (positive D S p b c).code :=
  (Reflection.reflect_labelled (Extra S p b c)).onWires _

def negative_labelled (D S : Type) [Fintype D] [Address D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (p b c : ℕ) : Code.Labelled 1 (negative D S p b c).code :=
  (Reflection.opposite_labelled (Extra S p b c)).onWires _

def selected_labelled (p c : ℕ) : Code.Labelled (w+1) (selected Q p c).code := by
  have hr := (rejection_labelled D (Fin b ⊕ A) p b c).mono (Nat.succ_pos w)
  exact (hr.onWires (Exact.spread _ inr)).append
    ((all_labelled h hw c p).onWires (Exact.spread _ inl))

def unit_labelled (p c : ℕ) : Code.Labelled (w+1) (unit p c Q).code := by
  have hy := (uniform_labelled D (Fin b ⊕ A) p b c).mono (Nat.succ_pos w)
  have hz := selected_labelled h hw p c
  exact (hy.onWires (Exact.spread _ inr)).append
    (((hz.onWires (Exact.spread _ inr)).append
      (hy.inverse.onWires (Exact.spread _ inl))).onWires (Exact.spread _ inl))

set_option maxHeartbeats 600000 in
def recovered_labelled (p c : ℕ) : Code.Labelled (w+1) (recovered Q p c).code := by
  have hu := unit_labelled h hw p c
  have hv := (negative_labelled D (Fin b ⊕ A) p b c).mono (Nat.succ_pos w)
  have hp := (positive_labelled D (Fin b ⊕ A) p b c).mono (Nat.succ_pos w)
  exact (hu.onWires (Exact.spread _ inr)).append
    (((hp.onWires (Exact.spread _ inr)).append
      (((hu.inverse.onWires (Exact.spread _ inr)).append
        (((hv.onWires (Exact.spread _ inr)).append
          (hu.onWires (Exact.spread _ inl))).onWires (Exact.spread _ inl))).onWires
            (Exact.spread _ inl))).onWires (Exact.spread _ inl))

end Layout

namespace Query

variable {D A : Type} [Fintype D] [Address D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
  {b k w : ℕ} {Q : Code (Cell D A b)}

def circuit_labelled (h : Code.Labelled w Q) (hw : 1 ≤ w) (q : ℕ)
    (hk : width (Fintype.card A) b q ≤ k) : Code.Labelled (w+1) (circuit Q q hk) :=
  (Layout.recovered_labelled h hw (q+4) (q+4)).onWires (Exact.link _ _ _
    ((Layout.width_recovered Q (q+4) (q+4)).trans hk))

end Query
end CoulombDynamics.Leaf
