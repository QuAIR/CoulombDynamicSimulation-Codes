module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Superposition
public import CoulombDynamics.Leaf.Mirror

/-!
# A physical three-call segment

The work registers of the three invocations and two reflections are
disjoint. The resulting circuit acts exactly as the cubic on the grid
register, with a polynomial length and a separate auxiliary width bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Partition

namespace Layout

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]
  {b : ℕ} (Q : Code (Query.Cell D A b)) (p c : ℕ)

def recovered : Exact (encodeReg D (Fin b ⊕ A) p b c)
    (Grid.segment (Query.call Q) 0 (1/2) 1 p b c) :=
  let R := unit p c Q
  let h := mul_eq_one_comm.mp (Grid.unit_unitary (Query.call Q) 0 (1/2) 1 p b c (Query.call_unitary Q))
  ((((R.mul (negative D (Fin b ⊕ A) p b c)).mul (R.adjoint h)).mul
    (positive D (Fin b ⊕ A) p b c)).mul R).cast rfl

def extraWidth (s p b c : ℕ) := s + (p + (1 + ((p+1)+((p+1)*b+c))))

theorem extra_le (S : Type) [Fintype S] (p b c : ℕ) :
    Fintype.card (Extra S p b c) ≤ extraWidth (Fintype.card S) p b c := by
  rw [card_extra, extraWidth]
  exact Nat.add_le_add_left (Nat.add_le_add_right (countBits_le p) _) _

def segmentGates (s p b c gates : ℕ) :=
  3 * unitGates s p b c gates + 20 * extraWidth s p b c + 10

def segmentWidth (s p b c : ℕ) := 3 * unitWidth s p b c + 3 * extraWidth s p b c + 2

theorem gates_recovered :
    (recovered Q p c).gates ≤ segmentGates (b+Fintype.card A) p b c Q.length := by
  have h := gates_unit p c Q
  have he := extra_le (Fin b ⊕ A) p b c
  have hp := gates_positive D (Fin b ⊕ A) p b c
  have hn := gates_negative D (Fin b ⊕ A) p b c
  simp only [Exact.gates] at h hp hn
  simp only [recovered, Exact.gates, Exact.cast, Exact.mul, Exact.adjoint, List.length_append,
    Code.length_onWires, Code.length_inverse, segmentGates]
  rw [show Fintype.card (Fin b ⊕ A) = b + Fintype.card A by simp] at h he
  omega

theorem width_recovered :
    Fintype.card (Extra (Fin b ⊕ A) p b c) + (recovered Q p c).width ≤
      segmentWidth (b+Fintype.card A) p b c := by
  have h := width_unit p c Q
  have he := extra_le (Fin b ⊕ A) p b c
  erw [recovered, Exact.width_cast, Exact.width_mul, Exact.width_mul, Exact.width_mul,
    Exact.width_mul, Exact.width_adjoint, width_positive, segmentWidth]
  change Fintype.card (Extra (Fin b ⊕ A) p b c) +
    ((unit p c Q).width + (Fintype.card (Extra (Fin b ⊕ A) p b c)+1) + (unit p c Q).width +
      (Fintype.card (Extra (Fin b ⊕ A) p b c)+1) + (unit p c Q).width) ≤ _
  rw [show Fintype.card (Fin b ⊕ A) = b + Fintype.card A by simp] at h he
  omega

end Layout
end CoulombDynamics.Leaf
