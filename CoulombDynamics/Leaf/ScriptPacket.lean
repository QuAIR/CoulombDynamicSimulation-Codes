module

public import CoulombDynamics.Leaf.MachineImage
public import CoulombDynamics.Leaf.DriverCost

/-!
# Serialized register programs and output tests

A script transmits a numerical transition table and four kinds of
output, with one test for each bit of the new record. The decoder
rebuilds the candidate circuits, including all pulse labels.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Script

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Workspace.Network CoulombDynamics.Leaf.Expr

abbrev Out (D : Type) := D ⊕ Unit ⊕ Unit ⊕ Unit

structure Packet (I J D : Type) [Fintype I] [Fintype J] [Fintype D] (n b s u : ℕ) where
  steps : ℕ
  short : steps ≤ n
  updates : Expr.Image (Regs I J steps) steps (2*b+1)
  output : Sheet (Fintype.card (Regs I J steps)) (Fintype.card (Out D)) (bill n s u+4)

namespace Packet

variable {I J D : Type} {n b s u w a : ℕ} {c : Script I J}
  (y : Expr (I ⊕ J)) (f : D → Condition (I ⊕ J))

def form (steps s : ℕ) : Out D → Expr (Regs I J steps)
  | .inl i => (resultBit steps (f i)).int 1 0
  | .inr (.inl _) => (active I J steps).int 1 0
  | .inr (.inr (.inl _)) => (acceptTicket steps s y).int 1 0
  | .inr (.inr (.inr _)) => (total I J steps).code s

theorem form_weight (s : ℕ) {steps : ℕ} (h : steps ≤ n)
    (hy : y.weight ≤ u) (hf : ∀ i, (f i).term.weight ≤ u) (j : Out D) :
    (form y f steps s j).weight ≤ bill n s u+4 := by
  rcases j with i|(_|(_|_)) <;> simp only [form,test_weight]
  · exact Nat.add_le_add_right (bit_cost (hf i) steps n s) 4
  · exact Nat.add_le_add_right (active_cost I J h) 4
  · exact Nat.add_le_add_right (ticket_cost h hy) 4
  · exact (code_cost I J h).trans (Nat.le_add_right _ 4)

variable [Fintype I] [Address I] [Fintype J] [Address J] [Fintype D] [Address D]

def pack (s : ℕ) (hc : Fits c n b) (hy : y.weight ≤ u) (hf : ∀ i, (f i).term.weight ≤ u) :
    Packet I J D n b s u where
  steps := c.length
  short := hc.length
  updates := Expr.Image.pack (moves c) (move_weight hc)
  output := Sheet.pack (form y f c.length s) (form_weight y f s hc.length hy hf)

variable [DecidableEq I] [DecidableEq J] [DecidableEq D]
  (v : I ⊕ J → Network D (Arithmetic.Z w))

def replay (p : Packet I J D n b s u) (hw : 0 < w) : RawScheme D w :=
  let program := Expr.Image.replay (start v p.steps) p.updates
  let expr := Sheet.replay (selectField (I:=Regs I J p.steps) w) (Out D) p.output
  let out i := program.thenNet (expr i)
  let yes i := (out i).thenNet (bit (.inr ⟨0,hw⟩))
  { move := assemble fun i => yes (.inl i)
    enabled := yes (.inr (.inl ()))
    allow := yes (.inr (.inr (.inl ())))
    angle := out (.inr (.inr (.inr ()))) }

@[simp] theorem replay_pack (s : ℕ) (hc : Fits c n b) (hy : y.weight ≤ u)
    (hf : ∀ i, (f i).term.weight ≤ u) (hw : 0 < w) :
    replay v (pack y f s hc hy hf) hw = driver v y f c s hw := by
  unfold pack replay
  dsimp only
  rw [Expr.Image.replay_pack,Sheet.replay_pack]
  rfl

theorem cost (s : ℕ) (hc : Fits c n b) (hy : y.weight ≤ u)
    (hf : ∀ i, (f i).term.weight ≤ u) (hw : 0 < w) (hv : ∀ i, (v i).size ≤ a)
    (mask : D → Bool) :
    ((replay v (pack y f s hc hy hf) hw).protect.check s mask).budget ≤
      checkedCost (Fintype.card D) (Fintype.card I + Fintype.card J) w a n b s u := by
  rw [replay_pack]
  exact driver_cost v y f hc hw hy hf hv mask

end Packet
end CoulombDynamics.Leaf.Script
