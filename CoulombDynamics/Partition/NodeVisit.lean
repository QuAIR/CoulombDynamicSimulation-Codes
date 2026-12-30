module

public import CoulombDynamics.Partition.DispatchVisit

/-!
# Resource and streaming costs of the three-call wrapper
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Workspace Workspace.Network Workspace.Routing Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 8192

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

open Dispatch Dispatch.Costs CoulombDynamics.Uniform

variable {H t v z : ℕ}

def rootPrice : Overhead := bigFee+firstFee+7
def cellPrice : Overhead := 60*(Costs.seed+tags)+205
def nodePrice : Overhead := 5*cellPrice+2*(2*rootPrice+1)
def opener : Overhead := Dispatch.probeCost (rootPrice+2) 1
def burst : Overhead :=
  let x := cellPrice+2
  x+1+2*x

def tracePrice : Overhead := (2*opener+2)+(4*burst+6)

namespace Dispatch.Costs.Room

variable (a : Room N Q P w H)
include a

theorem cell_price : cellCost N Q P ≤ cellPrice H :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add a.seeds a.label)) _

theorem root_price : Size H (Read.root w Q) rootPrice :=
  (big_cost a.storage Q).both (first_cost a.storage)

theorem node_price : nodeCost N Q P w ≤ nodePrice H :=
  Nat.add_le_add (Nat.mul_le_mul_left _ a.cell_price) (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ a.root_price) _))

end Dispatch.Costs.Room

def layerVisit (a : Room N Q P w H) (S m g : ℕ) (hS : 0 < S)
    (c : Code (SignalPlan.Bank Empty (SeedWires N Q P) (innerCount Q)))
    (hc : c.length ≤ 12*(Fintype.card (SeedWires N Q P)+innerCount Q)+41) :
    Visit (burst H) (S*burst H)
      (Bank.across (Array S w m g) (Fin S) (switch c)) := by
  have hl : (switch c).length ≤ cellPrice H :=
    (switch_length c).trans ((show 5*c.length ≤ cellCost N Q P by unfold cellCost; omega).trans
      a.cell_price)
  exact (Visit.fromWalk (Bank.acrossWalk _ S _ hl) hS).within

def wakeVisit (a : Room N Q P w H) (S m g : ℕ) (hS : 0 < S) (b : Bool) :
    Visit (burst H) (S*burst H) (wake N P S w m g a.four b) :=
  layerVisit a _ _ _ hS ((SignalPlan.inner a.four).start Empty (SeedWires N Q P) b)
    (by rw [SignalPlan.start_length]; omega)

def pulseVisit (a : Room N Q P w H) (S m g : ℕ) (hS : 0 < S) (b c : Bool) :
    Visit (burst H) (S*burst H) (pulse N P S w m g a.four b c) :=
  layerVisit a _ _ _ hS _ ((SignalPlan.inner a.four).reflect_length _ _ b c)

def openVisit (a : Room N Q P w H) (S m g : ℕ) (hS : 0 < S) :
    Visit (opener H) (S*opener H) (Head.openAll N Q P S w m g).program :=
  (Visit.readInto (Pace.rows S _ a.root_price) Head.ports (b := 1)
    (by simp [Fintype.card_prod]) hS).within

def nodeVisit (a : Room N Q P w H) (hS : 0 < S)
    {p q : Procedure (Register N Q P S w m g)} (x : Visit t v p.program) (y : Visit t z q.program) :
    Visit (t+tracePrice H) (S*tracePrice H+2*v+z) (nodeStage a.four p q).program := by
  let u := Visit.recovery (wakeVisit a S m g hS false)
    (pulseVisit a S m g hS true false) (pulseVisit a S m g hS false true)
    (wakeVisit a S m g hS true) x y
  let r := ((openVisit a S m g hS).frame u hS).allocate
  refine r.lift ?_ ?_
  · change _ ≤ t+((2*opener H+2)+(4*burst H+6))
    omega
  change _ ≤ S*((2*opener H+2)+(4*burst H+6))+2*v+z
  rw [Nat.mul_add S (2*opener H+2),Nat.mul_add S (4*_),Nat.mul_left_comm S 4]
  omega

end CoulombDynamics.Partition.Window
