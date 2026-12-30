module

public import CoulombDynamics.Leaf.DirectBudget

/-!
# A common precision overhead for direct execution

The overhead accounts for the padded workspace, the burst size
and nesting depth of the streaming program, and the bit widths needed
to specify its phases.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame



open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

open BoundedBy

namespace Direct

open Precision

namespace Job


def address_gates : BoundedBy H (fun j => j.c.address.xorOut.length) := by
  apply ((mul (const 2) address_bound).add (hL.mul hR)).mono
  intro j
  rw [Network.length_xorOut,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 j.c.address.cost_le) _

def load_rate : BoundedBy H (fun j => j.c.loadRate j.g) :=
  ((((address_gates.add (const 1)).add (quantumRate hR row_bound hL)).add (const 1)).add
    (sourceRate hR position_bound hL)).add (const 1)

def query_rate : BoundedBy H (fun j => j.c.queryRate j.A) := by
  have ha := (mul (const 2) budget_bound).mono (fun j => (Guide.checked j.A).length)
  exact (((load_rate.add (ha.add (const 1))).add (const 1)).add load_rate).add (const 1)

def circuit_rate : BoundedBy H (fun j => j.c.rate j.A j.Q) :=
  (query_gates work_bound hd hQ
    (((query_rate.add (mul (const 2) label_bound)).add (const 4)).add (const 50))).add (const 50)

def need (j : Job) := Query.width (Fintype.card (j.c.workspace j.A)) j.d j.Q
def depth (j : Job) := 6+2+2*(j.Q+4)+20
def printBits (j : Job) := (Guide.checked j.A).budget + j.s + j.Q + 128
def total (j : Job) := j.need + j.c.rate j.A j.Q + j.depth + j.printBits

def total_bound : BoundedBy H total := by
  have hc : BoundedBy H depth := add (add (const (6+2)) (mul (const 2) (hQ.add (const 4)))) (const 20)
  exact (((query_width work_bound hd hQ).add circuit_rate).add hc).add
    (((budget_bound.add hs).add hQ).add (const 128))

theorem meets {P : Overhead} (hP : ∀ j : Job, j.total ≤ P j.H) (j : Job) :
    j.need ≤ P j.H ∧ j.c.rate j.A j.Q ≤ P j.H ∧ j.depth ≤ P j.H ∧ j.printBits ≤ P j.H := by
  have := hP j
  unfold total at this
  omega

end Job
end Direct
end CoulombDynamics.Leaf
