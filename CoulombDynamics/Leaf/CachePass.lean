module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Pass

/-!
# Streaming table scans

At most one scan is needed per requested coordinate. The prefix and
payload widths enter the per-record rate, and each pass uses a constant
number of nested loops.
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

namespace Pass

variable {I D : Type} [Fintype I] [Address I] [Fintype D] [Address D] {w : ℕ}

def quantumRate (w D L : ℕ) :=
  10*w+2+5*(3*D)+L+1 + L*(10*w+2+5*(3*D))

def sourceRate (w D L : ℕ) :=
  10*w+2+5*D+L+1 + L*(10*w+2+5*D)

def quantum (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] (L : ℕ) :
    Pass (Fintype.card I) (quantumRate w (Fintype.card D) L) 2 (Cache.gather e D L) where
  length := by
    apply (Cache.gather_length e D L).trans
    rw [Nat.mul_left_comm L]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  walk := (Cache.gatherWalk e D L).mono le_rfl (Nat.le_add_right _ _) le_rfl

def source (e : I ↪ Word w) (f : I → Bits D) (L : ℕ) :
    Pass (Fintype.card I) (sourceRate w (Fintype.card D) L) 2 (Cache.classical e f L) where
  length := by
    apply (Cache.classical_length e f L).trans
    rw [Nat.mul_left_comm L]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  walk := (Cache.classicalWalk e f L).mono le_rfl (Nat.le_add_right _ _) le_rfl

end Pass
end CoulombDynamics.Leaf
