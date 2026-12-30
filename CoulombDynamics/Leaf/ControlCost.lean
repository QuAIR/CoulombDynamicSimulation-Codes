module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.PolynomialWindow

/-!
# Paying for the final control

The buffered enable wire and the gates for controlling the
recovered circuit are included in the same overhead.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

namespace WindowSpec

variable {Q : ℕ}

def cap_bound {D B : Type} [Fintype D] [DecidableEq D] [Fintype B] [Execution.Address B] [DecidableEq B]
    {d k : ℕ} (i : D) (p : Code (Query.Cell D B d))
    (h : usage (Fintype.card B) d Q p.length ≤ k) :
    Σ' t : Fintype.card (Fin (Query.width (Fintype.card B) d Q))+1 ≤ k,
      (Guard.dispatch i (Query.circuit p Q le_rfl) t).length ≤ k := by
  have h' : Fintype.card (Fin (Query.width (Fintype.card B) d Q))+1 ≤ k := by
    rw [Fintype.card_fin]
    exact (Nat.le_add_right _ _).trans h
  refine ⟨h',(Guard.length_dispatch i (Query.circuit p Q le_rfl) h').trans ?_⟩
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Query.length_circuit p Q le_rfl)) _).trans
    ((Nat.le_add_left _ _).trans h)

end WindowSpec
end CoulombDynamics.Leaf
