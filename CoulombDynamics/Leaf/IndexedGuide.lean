module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.TagConstants
public import CoulombDynamics.Leaf.DirectLoad

/-!
# Address circuitry with a precomputed row count

The guide uses the already indexed count both to interpret the draw
and to generate the sentinel for out-of-range requests. All small
comparisons are on natural numbers.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Direct.RecordCount

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Model CoulombDynamics.Frame
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates

set_option synthInstance.maxSize 2048

variable {n m q b d s H R : ℕ} {p : Parameters} {T : ℝ} {r : ScalarSample p T b}
variable (idx : RecordCount r n) (z : FinalTime.Stage)
    (hs : Branch.Shape r n m q (r.records n) d s H)

include idx hs in
def parsed :
    Request.Encoded (fun x => Expr.bits x) (Branch.loadCost H q (H+1)) (draw z n m q s r)
      (fun _ => r.records n) (fun _ => 1) := by
  let c := read z n m q s r
  have hp : Tape.Parsed (fun x => Expr.bits x) 1 z (fun x => (c x).1) (fun x => (c x).2) := by
    refine (Bus.inputs id).congr ?_
    intro x
    exact (c.symm_apply_apply x).symm
  exact hp.request hs.tape.index hs.address (idx.field _ hs.records)
    (NatField.bounded _ _ (show 0 < 2^H by positivity))

include idx hs in
def ordinal_fields (j : Choice q) :
    Bus (fun x => Expr.bits x) (keyCost H q R)
      (fun x => key (R:=R) n r (draw z n m q s r x) j) := by
  let hv := idx.parsed z hs
  let hN := idx.field (X:=Bits (Wires z n m q s r)) (fun x => Expr.bits x) hs.records
  exact if hj : j.val < q+1 then
    (NatField.choose (hv.active j.val hj) (hv.index hj) hN).digits R
  else by
    refine ((hN.mono (b:=Request.Encoded.activeCost q (Branch.loadCost H q (H+1)) +
      Request.Encoded.indexCost q (Branch.loadCost H q (H+1)) + (H+1) + 2)
      (by omega)).digits R).congr ?_
    intro x
    rw [key,ordinal,ite_eq_right (fun ⟨_,hk⟩ => hj hk.pos)]

include idx hs in
def address_network (R : ℕ) :
    { p : Network (Wires z n m q s r) (Choice q × Fin R) // p.size ≤ addressCost H q R ∧
      ∀ x, p.run x = Function.uncurry (key (R:=R) n r (draw z n m q s r x)) } := by
  have hv : Bus (fun x => Expr.bits x) (keyCost H q R)
      (fun x => Function.uncurry (key (R:=R) n r (draw z n m q s r x))) :=
    Bus.rows (fun j => idx.ordinal_fields (R:=R) z hs j)
  obtain ⟨p,hp,hu⟩ := hv.compile
  refine ⟨p,?_,hu⟩
  simpa only [addressCost,Choice,Fintype.card_prod,Fintype.card_fin] using hp

include idx hs in
def guide (hR : r.records n < 2^R) :
    { c : Guide z r n m q s R // c.address.size ≤ addressCost H q R } := by
  obtain ⟨p,hp,he⟩ := idx.address_network z hs R
  exact ⟨⟨hR,p,he⟩,hp⟩

end CoulombDynamics.Leaf.Direct.RecordCount
