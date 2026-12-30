module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.TransitWalk
public import CoulombDynamics.Partition.Visit
public import CoulombDynamics.Partition.MoveStage
public import CoulombDynamics.Partition.RatesPoly
public import CoulombDynamics.Partition.CellArray

/-!
# Streams for dyadically padded transfers and independent local gates
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Workspace Workspace.Routing Execution CoulombDynamics.Uniform
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

namespace RatesPoly

open Execution.Overhead

def sortFee (k w d : Overhead) := (k+1)^2 * ((26*w^2+144*w+15+15*(w+d))+2)+1

def device (k w d : Overhead) :=
  let x := wide k w
  let y := sortFee k x d
  let t := 4*x+2+(d+1)*5+1+(y+y+1)+1
  let q := t+(d+1)*5+1+t+1
  let b := (space k w d+1)*9
  b+q+1+b+1

theorem device_bound {k w d : Overhead} {H i j r : ℕ}
    (hk : i ≤ k H) (hw : j ≤ w H) (hd : r ≤ d H) :
    Transit.deviceRate i j r ≤ device k w d H := by
  change _ ≤ Transit.deviceRate (k H) (w H) (d H)
  unfold Transit.deviceRate Transit.stageRate Exchange.applyRate Exchange.stageRate
    Exchange.bothRate sortRate Exchange.space Exchange.bankSpace switchCost Exchange.wide
  gcongr

end RatesPoly

namespace Transit

variable {S T I D : Type} {w k n a z : ℕ} [Fintype S] [Address S] [Fintype T] [Address T] [Fintype I] [Address I]
  [DecidableEq I] (e : (S ⊕ T) ↪ Index (k+1)) (f : T → ℕ)

def routed (I : Type) [Fintype I] [Address I] [DecidableEq I] (w : ℕ)
    (hr : deviceRate k w (Fintype.card I) ≤ a) (hp : 2^(k+1) ≤ n*z) :
    Walk n ((z+1)*a) 8 (device e f w I) :=
  ((deviceWalk e f w I).mono le_rfl hr le_rfl).scale (hp.trans_eq (Nat.mul_comm ..))

def moveVisit (j : Ports S T I w ↪ D) (hr : deviceRate k w (Fintype.card I) ≤ a)
    (hp : 2^(k+1) ≤ n*z) (hn : 0 < n) :
    Visit ((z+1)*a+8) (n*(2*((z+1)*a))) (moveStage j e f).program :=
  Visit.fromWalk ((routed e f I w hr hp).compile.onWires
    (Function.Embedding.sumMap j (Function.Embedding.refl _))) hn

end Transit

namespace Bank

variable {D X : Type} {a n : ℕ}

def passes (p : Fin n → Program D) (h : ∀ i, (p i).length ≤ a) :
    Walk n (a+2) 1 (array p) :=
  Walk.pass n (Address.entries _) p h (by simp)

def togetherWalk (p : Fin n → Program D) (h : ∀ i, (p i).length ≤ a) :
    Walk n (a+2) 1 (together p) :=
  passes (programs p) (fun i => (Program.length_onWires _ _).le.trans (h i))

def acrossWalk (X : Type) (n : ℕ) (p : Program D) (h : p.length ≤ a) :
    Walk n (a+2) 1 (across X (Fin n) p) :=
  (togetherWalk (fun _ => p) (fun _ => h)).onWires Function.Embedding.inr

end Bank

end CoulombDynamics.Partition
