module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.PrintCounted

/-!
# Printing preparation, rejection and coherent recovery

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

variable {D A S : Type} [Fintype D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
  [Fintype S] [Address S] [DecidableEq S] {p b w : ℕ} {Q : Code (Query.Cell D A b)}
  (h : Code.Printable w Q) (hw : 1 ≤ w)

theorem rejection_printable (D S : Type) [Fintype D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (p b c : ℕ) : Code.Printable 1 (rejection D S p b c).code := by
  have hf : Code.Printable 0 flip := .cons (Pulse.Printable.flip _) .nil
  have ht : Code.Printable 1 (bitTest p b c).code :=
    (Sampling.reject p b c).enable_printable 1 hf
  exact ht.onWires (Exact.insert (flagWires D S p b c) _)

theorem uniform_printable (D S : Type) [Fintype D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (p b c : ℕ) : Code.Printable 1 (uniform D S p b c).code :=
  ((hadamard_printable (Grid.CoinWires p b c)).onWires (inl (β:=Empty))).onWires
    (Exact.insert (coinWires D S p b c) _)

theorem positive_printable (D S : Type) [Fintype D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (p b c : ℕ) : Code.Printable 1 (positive D S p b c).code :=
  (Reflection.reflect_printable (Extra S p b c)).onWires _

theorem negative_printable (D S : Type) [Fintype D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (p b c : ℕ) : Code.Printable 1 (negative D S p b c).code :=
  (Reflection.opposite_printable (Extra S p b c)).onWires _

include h hw

theorem selected_printable (p c : ℕ) : Code.Printable (w+1) (selected Q p c).code := by
  have hr := (rejection_printable D (Fin b ⊕ A) p b c).mono (Nat.succ_pos w)
  exact (hr.onWires (Exact.spread _ inr)).append
    ((all_printable h hw c p).onWires (Exact.spread _ inl))

theorem unit_printable (p c : ℕ) : Code.Printable (w+1) (unit p c Q).code := by
  have hy := (uniform_printable D (Fin b ⊕ A) p b c).mono (Nat.succ_pos w)
  have hz := selected_printable h hw p c
  exact (hy.onWires (Exact.spread _ inr)).append
    (((hz.onWires (Exact.spread _ inr)).append
      (hy.inverse.onWires (Exact.spread _ inl))).onWires (Exact.spread _ inl))

set_option maxHeartbeats 600000 in
theorem recovered_printable (p c : ℕ) : Code.Printable (w+1) (recovered Q p c).code := by
  have hu := unit_printable h hw p c
  have hv := (negative_printable D (Fin b ⊕ A) p b c).mono (Nat.succ_pos w)
  have hp := (positive_printable D (Fin b ⊕ A) p b c).mono (Nat.succ_pos w)
  exact (hu.onWires (Exact.spread _ inr)).append
    (((hp.onWires (Exact.spread _ inr)).append
      (((hu.inverse.onWires (Exact.spread _ inr)).append
        (((hv.onWires (Exact.spread _ inr)).append
          (hu.onWires (Exact.spread _ inl))).onWires (Exact.spread _ inl))).onWires
            (Exact.spread _ inl))).onWires (Exact.spread _ inl))

end Layout

namespace Query

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
  {b k w : ℕ} {Q : Code (Cell D A b)}

theorem circuit_printable (h : Code.Printable w Q) (hw : 1 ≤ w) (q : ℕ)
    (hk : width (Fintype.card A) b q ≤ k) : Code.Printable (w+1) (circuit Q q hk) :=
  (Layout.recovered_printable h hw (q+4) (q+4)).onWires (Exact.link _ _ _
    ((Layout.width_recovered Q (q+4) (q+4)).trans hk))

end Query
end CoulombDynamics.Leaf
