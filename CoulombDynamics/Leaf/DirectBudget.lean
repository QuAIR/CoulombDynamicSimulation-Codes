module

public import CoulombDynamics.Leaf.PolynomialLoad
public import CoulombDynamics.Leaf.DirectPass

/-!
# Charging the direct working registers

The packed record count can be exponential in the precision. It only
enters the argument through the length of a draw and a storage address.
The same bounds apply before and after the checked reversible move.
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

structure Job where
  z : FinalTime.Stage
  n : ℕ
  m : ℕ
  g : ℕ
  q : ℕ
  b : ℕ
  Q : ℕ
  H : ℕ
  p : Parameters
  T : ℝ
  r : ScalarSample p T b
  c : Guide z r n m q (ticket Q q) (b+H+2)
  a : ℕ
  A : RawScheme (Port z r n m g q (clock Q H) (ticket Q q) (b+H+2)) a
  particles : n ≤ 2^H
  cutoff : m ≤ 2^H
  spin : g ≤ 2^H
  order : q ≤ H
  samples : b ≤ H
  accuracy : Q ≤ H
  roster : r.records n ≤ 2^H
  keys : c.address.size ≤ addressCost (internal Q q H) q (b+H+2)
  charge : (Guide.checked A).budget ≤ cost
      (Fintype.card (Port z r n m g q (clock Q H) (ticket Q q) (b+H+2)))
      (internal Q q H) q b (clock Q H) (ticket Q q) (b+H+2) (bandsNeeded n m)

namespace Job

abbrev R (j : Job) := j.b+j.H+2
abbrev L (j : Job) := binarySize (j.q+1)
abbrev d (j : Job) := clock j.Q j.H
abbrev s (j : Job) := ticket j.Q j.q
abbrev K (j : Job) := internal j.Q j.q j.H
abbrev labels (j : Job) := Wires j.z j.n j.m j.q j.s j.r
abbrev positions (j : Job) := Window.Position j.R
abbrev rows (j : Job) := RecordWires j.m j.g
abbrev fields (j : Job) := Port j.z j.r j.n j.m j.g j.q j.d j.s j.R

def hb : BoundedBy H b := (input H).mono samples
def hq : BoundedBy H q := (input H).mono order
def hQ : BoundedBy H Q := (input H).mono accuracy
def hR : BoundedBy H R := (hb.add (input H)).add (const 2)
def hL : BoundedBy H L := binary hq
def hd : BoundedBy H d := clock_bound hQ
def hs : BoundedBy H s := ticket_bound hQ hq
def hK : BoundedBy H K := internal_bound hQ hq

def label_bound : BoundedBy H (fun j => Fintype.card j.labels) :=
  address (z:=z) particles cutoff roster hq hs

def row_bound : BoundedBy H (fun j => Fintype.card j.rows) := record cutoff spin

def position_bound : BoundedBy H (fun j => Fintype.card j.positions) := position hR

def store_bound : BoundedBy H (fun j => Fintype.card (Store j.m j.g j.q j.R)) := by
  apply ((hL.mul row_bound).add (hL.mul position_bound)).mono
  intro j
  unfold Store Choice rows positions L
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]

def field_bound : BoundedBy H (fun j => Fintype.card j.fields) := by
  apply ((store_bound.add hd).add label_bound).mono
  intro j
  unfold fields Port Branch.Ports
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]

def address_bound : BoundedBy H (fun j => j.c.address.size) :=
  (direct_keys hK hq hR).mono keys

def budget_bound : BoundedBy H (fun j => (Guide.checked j.A).budget) :=
  (branch_driverCost field_bound hK hq hb hd hs hR (hK.add (const 1)) (const 1)
    ((branch_storeCost hK (const 1)).add (const 1)) (bands particles cutoff)).mono charge

def memory_bound : BoundedBy H (fun j => Fintype.card (j.c.Scratch j.g)) := by
  have hi := hL.mul hR
  apply (hi.add (store_bound.add ((hR.add (const 1)).add (hi.add address_bound)))).mono
  intro j
  unfold Guide.Scratch Dock.Buffer
  rw [Fintype.card_sum, Fintype.card_sum (α:=Store _ _ _ _),
    Fintype.card_sum (α:=Cache.Work j.R j.L), Fintype.card_sum (α:=Choice _ × Fin _),
    Fintype.card_prod, Cache.work_card j.R j.L, Fintype.card_fin, Fintype.card_fin]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left j.c.address.memory_le _) _) _) _

def work_bound : BoundedBy H (fun j => Fintype.card (j.c.workspace j.A)) := by
  apply ((memory_bound.add budget_bound).add label_bound).mono
  intro j
  unfold Guide.workspace
  rw [Fintype.card_sum,Fintype.card_sum]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Guide.checked j.A).width _) _

end Job
end Direct
end CoulombDynamics.Leaf
