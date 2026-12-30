module

public import CoulombDynamics.Partition.Within
public import CoulombDynamics.Partition.PackedVisit
public import CoulombDynamics.Partition.DispatchSetup

/-!
# Bounded visits added by each coherent child invocation
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Workspace Workspace.Network Workspace.Routing Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 8192

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

open Costs CoulombDynamics.Uniform

variable {H v t : ℕ} [NeZero S]

def probeCost (a b : Overhead) :=
  let z := a+(b+1)*3+1+a+1
  z+(a+3)+2*z

def moveCost : Overhead :=
  let z := (8+1 : Overhead)*RatesPoly.device (Overhead.input+1) Overhead.input RatesPoly.record
  z+8+2*z

def loadVisitCost : Overhead := probeCost planFee Costs.output + moveCost + 1 + moveCost + 1

def unaryCost : Overhead :=
  let z := (tags+1)+2
  z+1+2*z

def traceCost : Overhead := (2*loadVisitCost+2)+(unaryCost+1)

def loadVisit (a : Room N Q P w H) (hs : S ≤ 2^w) (hr : R ≤ S)
    (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Visit (loadVisitCost H) (S*loadVisitCost H)
      (load m g (plan N Q P w R hs) (pads S R)).program := by
  have hS := NeZero.pos S
  have hk := rank_limit hs hr a.storage
  have hw : w ≤ Overhead.input H := a.storage
  have hp : 2^(Transit.rankBits S R+1) ≤ S*8 := (pad_limit hS hr).trans_eq (Nat.mul_comm ..)
  have hb : Fintype.card (Fin S × Output Q w) ≤ S*Costs.output H := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ a.out
  let x : Visit (probeCost planFee Costs.output H) (S*probeCost planFee Costs.output H)
      (write (R := R) m g (plan N Q P w R hs)).program :=
    (Visit.readInto (a.schedule R hs a.storage) reader hb hS).within
  let y : Visit (moveCost H) (S*moveCost H) (forms m g (pads S R) N Q P w).program :=
    (Transit.moveBits (pads S R) Fin.val formPort
      (Transit.packedBits S R w _) (Transit.dispatch_literal S R w _)
      (RatesPoly.device_bound hk hw (header_bits a.storage hm hg)) hp hS).within
  let z : Visit (moveCost H) (S*moveCost H) (parcels m g (pads S R) N Q P w).program :=
    (Transit.moveBits (pads S R) Fin.val parcelPort
      (Transit.packedBits S R w _) (Transit.dispatch_literal S R w _)
      (RatesPoly.device_bound hk hw (parcel_bits a.storage hm hg)) hp hS).within
  exact (x.layer y hS).layer z hS

def phaseVisit (a : Room N Q P w H) (S R m g : ℕ) [NeZero S] :
    Visit (unaryCost H) (S*unaryCost H) (signList N Q P S R w m g) := by
  have hl : (Code.compile (Wall.phase (innerCount Q+1))).length ≤ tags H+1 := by
    rw [Code.length_compile,Wall.phase_length]
    exact Nat.succ_le_succ a.label
  exact (Visit.fromWalk ((Bank.togetherWalk
    (fun _ : Fin S => Code.compile (Wall.phase (innerCount Q+1))) (fun _ => hl)).onWires
      phasePort) (NeZero.pos S)).within

def callVisit (a : Room N Q P w H) (hs : S ≤ 2^w) (hr : R ≤ S)
    (hm : m ≤ 2^H) (hg : g ≤ 2^H)
    {c : Procedure (Array R w m g)} (x : Visit t v c.program) :
    Visit (t+traceCost H) (S*traceCost H+v) (call N Q P hs c).program := by
  let y : Visit (t+(unaryCost H+1)) (S*(unaryCost H+1)+v)
      (kernel m g N Q P S c).program :=
    (x.place childPort).post (phaseVisit a S R m g).quick (NeZero.pos S)
  let z := ((loadVisit a hs hr hm hg).frame y (NeZero.pos S)).allocate
  refine z.lift ?_ ?_
  · change _ ≤ t+((2*loadVisitCost H+2)+(unaryCost H+1))
    omega
  change _ ≤ S*((2*loadVisitCost H+2)+(unaryCost H+1))+v
  rw [Nat.mul_add S (2*loadVisitCost H+2),Nat.add_assoc]

end CoulombDynamics.Partition.Window.Dispatch
