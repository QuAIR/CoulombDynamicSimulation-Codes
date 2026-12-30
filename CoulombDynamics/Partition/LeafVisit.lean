module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.SmallProcedure
public import CoulombDynamics.Partition.PlanRates
public import CoulombDynamics.Partition.PackedVisit

/-!
# Bounded streaming of all parallel leaf calls
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.LeafTransfer

open Workspace Workspace.Network Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

open Execution.Overhead

variable {H : ℕ}

open CoulombDynamics.Uniform ColorWord RatesPoly
open Dispatch.Costs

variable {M : Type} {q : Program (LeafBus Q w m g ⊕ M)}

def keyRate : Overhead :=
  let b := pair ((Dispatch.Costs.header+1)*3) ((input+1)*3) Dispatch.Costs.header input
  link b (pass (keys input)) (Dispatch.Costs.header+input)

def keyBurst : Overhead := keyRate+(2*input+1)*3+1+keyRate+1

def deviceBurst : Overhead :=
  (4*(1+RatesPoly.width)+1)*RatesPoly.device (2*input) (2*input) record

def transferBurst : Overhead := keyBurst + deviceBurst + 1

def solveBurst (leaf : Overhead) : Overhead := 2*transferBurst+(leaf+2)+2

def solveStack : Overhead := keyRate+15

def traceCost (leaf : Overhead) : Overhead := solveBurst leaf+solveStack+2*solveBurst leaf

def keyPace (a : Room N Q P w H) (S : ℕ) : Pace S (keyRate H) (LeafKey.program Q S w) := by
  have hw := cardWord a.storage
  have hc : Fintype.card (Routing.Block S (Fin w)) ≤ S * H := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ a.storage
  have he : (LeafKey.pick Q w).size ≤ keys input H := by
    refine (LeafKey.pick_size Q w).trans (le_trans ?_ (keys_bound (w := input) (H := H) a.storage))
    unfold LeafKey.cost
    omega
  exact ((Pace.keep S _ a.heads).zip
    (Pace.constants _ (LeafKey.indices S w) hc) a.heads hw).series
      (Pace.rows S _ he) (cardPlus a.heads hw)

def transferWalk (a : Room N Q P w H) (M : Type)
    (hs : S < 2^w) (hS : 0 < S) (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Walk S (transferBurst H) (keyRate H+12) (transfer (plan S Q) w m g M) := by
  have hk : levels S Q ≤ (2*input : Overhead) H :=
    (Transit.dual_bound S (leafWidth Q) hs a.leaves).trans (Nat.mul_le_mul_left _ a.storage)
  have hd : Fintype.card (Row w m g) ≤ record H := Transit.row_le a.storage hm hg
  have hw : 2*w ≤ (2*input : Overhead) H := Nat.mul_le_mul_left _ a.storage
  have hc : Fintype.card (Routing.Block S (Fin (2*w))) ≤ S*(2*input : Overhead) H := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ hw
  have hr : 2^(levels S Q+1) ≤ S*(4*(1+RatesPoly.width) : Overhead) H :=
    (rows hS Q).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (width_bound a.four a.Qle) _)))
  let x := (keyPace a S).clean hc
  let y := Transit.routedBits (plan S Q) flat (Row w m g) (2*w)
    (Transit.packedBits S (S * leafWidth Q) (2*w) _) (Transit.leaf_literal S Q (2*w) _)
    (device_bound hk hw hd) hr
  exact ((x.embed probe).append (y.embed channel)).mono le_rfl le_rfl (by omega)

def solveWalk (a : Room N Q P w H) (leaf : Overhead) (hq : q.length ≤ leaf H)
    (hs : S < 2^w) (hS : 0 < S) (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Walk S (solveBurst leaf H) (solveStack H) (solve (plan S Q) q) := by
  let x := (transferWalk a M hs hS hm hg).compile
  let y := Bank.passes (applyAt (levels S Q) S q)
    (fun i => (Program.length_onWires _ _).le.trans hq)
  exact (x.surround y).mono le_rfl le_rfl (by change max _ _ + 2 ≤ keyRate H + 15; omega)

def visit [Fintype M] [Address M] [DecidableEq M] (a : Room N Q P w H) (leaf : Overhead)
    (hq : q.length ≤ leaf H) (hs : S < 2^w) (hS : 0 < S) (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Visit (traceCost leaf H) (S*traceCost leaf H) (procedure S q).program :=
  (Visit.fromWalk (solveWalk a leaf hq hs hS hm hg) hS).lift
    (Nat.le_add_right ..) (Nat.mul_le_mul_left _ (Nat.le_add_left ..))

end CoulombDynamics.Partition.Window.LeafTransfer
