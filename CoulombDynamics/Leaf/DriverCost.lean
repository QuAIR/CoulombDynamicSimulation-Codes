module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.ScriptDriver

/-!
# Primitive resource bounds for the script driver

The estimate uses the number of registers, the largest input
network, and the script length and expression weights. It includes
all four output networks and the cost of the round-trip check.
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
open CoulombDynamics.Workspace.Network CoulombDynamics.Leaf.Expr
namespace Script

variable {I J : Type} {σ : I → ℤ} {r t : J → ℤ} {p : Polar}
    {k n b : ℕ} {c : Script I J}

variable {D : Type} [Fintype D] [Address D] [DecidableEq D] {w a : ℕ}
  (v : I ⊕ J → Network D (Arithmetic.Z w))

variable [Fintype I] [Address I] [Fintype J] [Address J] [DecidableEq I] [DecidableEq J]
  {s u : ℕ} (y : Expr (I ⊕ J)) (f : D → Condition (I ⊕ J))

def driverCost (d i w a n b s u : ℕ) :=
  let o := outCost i w a n b (bill n s u+4)
  let z := o + 1 + (1+w)
  (d+1)*(z+d+3)

def checkedCost (d i w a n b s u : ℕ) :=
  RawScheme.cost d w (driverCost d i w a n b s u)

theorem driver_cost (hc : Fits c n b) (hw : 0 < w)
    (hy : y.weight ≤ u) (hf : ∀ i, (f i).term.weight ≤ u)
    (hv : ∀ i, (v i).size ≤ a) (mask : D → Bool) :
    ((driver v y f c s hw).protect.check s mask).budget ≤
      checkedCost (Fintype.card D) (Fintype.card I + Fintype.card J) w a n b s u := by
  let o := outCost (Fintype.card I + Fintype.card J) w a n b (bill n s u+4)
  let z := o + 1 + (1+w)
  let d := Fintype.card D
  have ht {e : Condition (Regs I J c.length)} (he : e.term.weight ≤ bill n s u) :
      (test v c hw e).size ≤ z := test_size _ hc hv hw he
  have hz : z ≤ (d+1)*(z+d+3) :=
    (by omega : z ≤ z+d+3).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  unfold checkedCost
  apply RawScheme.budget
  · refine (assemble_size _ (fun i => ht (bit_cost (hf i) _ _ _))).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.le_succ d)
  · exact (ht (active_cost I J hc.length)).trans hz
  · exact (ht (ticket_cost hc.length hy)).trans hz
  · have he := code_cost (s:=s) (u:=u) I J hc.length
    have he' : (output v c ((total I J c.length).code s)).size ≤ o :=
      output_size _ hc hv (he.trans (Nat.le_add_right _ 4))
    exact he'.trans ((show o ≤ z by unfold z; omega).trans hz)

end Script
end CoulombDynamics.Leaf
