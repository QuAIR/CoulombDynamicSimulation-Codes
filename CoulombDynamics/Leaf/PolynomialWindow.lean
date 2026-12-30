module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.PolynomialInputs
public import CoulombDynamics.Leaf.EmptyWindow

/-!
# From register sizes to the controlled interval cost

The actual query may use fewer wires than its budget. Both the gate
bound and the padded workspace use a single polynomial selected for
all possible raw schemes and all input precisions.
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

open BoundedBy

namespace WindowSpec
open Precision

def usage (a d Q l : ℕ) := Query.width a d Q + 1 + (5*Query.gates a d Q l+2)

def charge (z : FinalTime.Stage) (n m g q w R b Q H : ℕ) :=
  Branch.WindowData.cost
    (Fintype.card (Branch.WindowData.Port z n m g q w (clock Q H) (ticket Q q) R))
    (internal Q q H) q b (clock Q H) (ticket Q q) R w (bandsNeeded n m)

def labels (z : FinalTime.Stage) (n m q w Q : ℕ) :=
  Fintype.card (Address z m (bandsNeeded n m) q (ticket Q q) w)

structure Load where
  z : FinalTime.Stage
  n : ℕ
  m : ℕ
  g : ℕ
  q : ℕ
  w : ℕ
  R : ℕ
  b : ℕ
  Q : ℕ
  H : ℕ
  a : ℕ
  l : ℕ
  particles : n ≤ 2^H
  cutoff : m ≤ 2^H
  spin : g ≤ 2^H
  order : q ≤ H
  roster : w ≤ H
  width : R ≤ H
  samples : b ≤ H
  accuracy : Q ≤ H
  space : a ≤ charge z n m g q w R b Q H + labels z n m q w Q
  length : l ≤ 2*charge z n m g q w R b Q H + 2*labels z n m q w Q

namespace Load

def rowSize (x : Load) := Fintype.card (Window.Row x.R x.m x.g)
def portSize (x : Load) :=
  Fintype.card (Branch.WindowData.Port x.z x.n x.m x.g x.q x.w (clock x.Q x.H) (ticket x.Q x.q) x.R)

def row_bound : BoundedBy H rowSize := by
  have hw := (input H).mono width
  apply ((add (const 13) (mul (const 17) hw)).add
    (mul (const 2) (record cutoff spin))).mono
  intro x
  rw [rowSize,Window.row_count,card_recordWires]

def label_bound : BoundedBy H (fun x => labels x.z x.n x.m x.q x.w x.Q) := by
  have hq := (input H).mono order
  have hs := ticket_bound ((input H).mono accuracy) hq
  exact address (z:=z) particles cutoff (fun x => x.roster.trans (Nat.lt_two_pow_self.le)) hq hs

def port_bound : BoundedBy H portSize := by
  have hw := (input H).mono roster
  have hd := clock_bound ((input H).mono accuracy)
  apply (((hw.mul row_bound).add hd).add label_bound).mono
  intro x
  unfold portSize Branch.WindowData.Port Branch.Ports Window.Array rowSize labels
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

def charge_bound : BoundedBy H (fun x => charge x.z x.n x.m x.g x.q x.w x.R x.b x.Q x.H) := by
  have hq := (input H).mono order
  have hQ := (input H).mono accuracy
  exact branch_WindowData_cost port_bound (internal_bound hQ hq) hq ((input H).mono samples)
    (clock_bound hQ) (ticket_bound hQ hq) ((input H).mono width) ((input H).mono roster)
    (bands particles cutoff)

def usage_bound : BoundedBy H (fun x => usage x.a (clock x.Q x.H) x.Q x.l) := by
  have hQ := (input H).mono accuracy
  have hd := clock_bound hQ
  have ha := (charge_bound.add label_bound).mono space
  have hl := ((mul (const 2) charge_bound).add (mul (const 2) label_bound)).mono length
  exact add (add (query_width ha hd hQ) (const 1))
    (add (mul (const 5) (query_gates ha hd hQ hl)) (const 2))

end Load
end WindowSpec
end CoulombDynamics.Leaf
