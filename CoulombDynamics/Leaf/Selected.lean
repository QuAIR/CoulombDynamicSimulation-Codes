module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Compressed
public import CoulombDynamics.Leaf.Flag

/-!
# Controlled branches with their exact rejection test

The compressed word and the independent final flag share the coin register.
Their commuting actions combine to the desired block on every basis state.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution
open scoped Kronecker

namespace Layout

set_option synthInstance.maxSize 1024

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
  {b : ℕ} (Q : Code (Query.Cell D A b)) (p c : ℕ)

def selected :
    Exact (encodeReg D (Fin b ⊕ A) p b c) (blockDiagonal fun u =>
      Grid.branch (Query.call Q) 0 (1/2) 1 (Grid.coinEquiv p b c u)) := by
  refine ((allCalls Q c p).mul (rejection D (Fin b ⊕ A) p b c)).cast ?_
  rw [lift, rejectMatrix, ← Matrix.blockDiagonal_mul]
  congr 1
  funext u
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rfl

theorem gates_selected : (selected Q p c).gates ≤
    (p+1) * positionGates (Fintype.card (Fin b ⊕ A)) p b Q.length + (2*rejectCost p c + 5) := by
  rw [selected, Exact.gates_cast, Exact.gates_mul]
  exact Nat.add_le_add (gates_allCalls _ _ _) (gates_rejection _ _ _)

theorem width_selected : (selected Q p c).width ≤
    (p+1) * positionWidth (Fintype.card (Fin b ⊕ A)) p b + (1+rejectCost p c) := by
  rw [selected, Exact.width_cast, Exact.width_mul]
  exact Nat.add_le_add (width_allCalls _ _ _) (width_rejection _ _ _)

end Layout
end CoulombDynamics.Leaf
