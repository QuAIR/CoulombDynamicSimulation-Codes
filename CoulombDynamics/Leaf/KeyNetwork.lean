module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.DirectKeys
public import CoulombDynamics.Leaf.BusNetwork

/-!
# Computing the address vector with a small network

The decoded roster draw provides a validity flag and row index for
each potential slot. No work word is indexed by the full table.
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

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}



namespace Direct

variable {H R : ℕ} {u δ : ℝ} {h : 0 < r.beta}

abbrev Wires (z : FinalTime.Stage) (n m q s : ℕ) (r : ScalarSample p T b) :=
  Address z m (bandsNeeded n m) q s (r.records n)

def read (z : FinalTime.Stage) (n m q s : ℕ) (r : ScalarSample p T b) :=
  parse z m (bandsNeeded n m) q s (r.records n)

def draw (z : FinalTime.Stage) (n m q s : ℕ) (r : ScalarSample p T b)
    (x : Bits (Wires z n m q s r)) :=
  Rates.request ((read z n m q s r) x).2

def keyCost (H q R : ℕ) :=
  let a := Branch.loadCost H q (H+1)
  digitCost R (Request.Encoded.activeCost q a + Request.Encoded.indexCost q a + (H+1) + 2)

def addressCost (H q R : ℕ) :=
  Formula.Bus.circuitCost (binarySize (q+1)*R) (keyCost H q R)

variable (z : FinalTime.Stage)
    (hs : Branch.Shape r n m q (r.records n) d s H)

include hs in
def parsed :
    Request.Encoded (fun x => Expr.bits x) (Branch.loadCost H q (H+1)) (draw z n m q s r)
      (fun _ => r.records n) (fun _ => 1) := by
  let c := read z n m q s r
  have hp : Tape.Parsed (fun x => Expr.bits x) 1 z (fun x => (c x).1) (fun x => (c x).2) := by
    refine (Bus.inputs id).congr ?_
    intro x
    exact (c.symm_apply_apply x).symm
  exact hp.request hs.tape.index hs.address (NatField.bounded _ _ hs.records)
    (NatField.bounded _ _ (show 0 < 2^H by positivity))

include hs in
def ordinal_fields (j : Choice q) :
    Bus (fun x => Expr.bits x) (keyCost H q R)
      (fun x => key (R:=R) n r (draw z n m q s r x) j) := by
  have hv := parsed z hs
  have hN := NatField.bounded (X:=Bits (Wires z n m q s r)) (fun x => Expr.bits x) _ hs.records
  by_cases hj : j.val < q+1
  · exact (NatField.choose (hv.active j.val hj) (hv.index hj) hN).digits R
  · refine ((hN.mono (b:=Request.Encoded.activeCost q (Branch.loadCost H q (H+1)) +
      Request.Encoded.indexCost q (Branch.loadCost H q (H+1)) + (H+1) + 2)
      (by omega)).digits R).congr ?_
    intro x
    rw [key,ordinal,ite_eq_right (fun ⟨_,hk⟩ => hj hk.pos)]

include hs in
def address_network (R : ℕ) :
    { p : Network (Wires z n m q s r) (Choice q × Fin R) // p.size ≤ addressCost H q R ∧
      ∀ x, p.run x = Function.uncurry (key (R:=R) n r (draw z n m q s r x)) } := by
  have hv : Bus (fun x => Expr.bits x) (keyCost H q R)
      (fun x => Function.uncurry (key (R:=R) n r (draw z n m q s r x))) :=
    Bus.rows (fun j => ordinal_fields (R:=R) z hs j)
  obtain ⟨p,hp,hu⟩ := hv.compile
  refine ⟨p,?_,hu⟩
  simpa only [addressCost,Choice,Fintype.card_prod,Fintype.card_fin] using hp

end Direct
end CoulombDynamics.Leaf
