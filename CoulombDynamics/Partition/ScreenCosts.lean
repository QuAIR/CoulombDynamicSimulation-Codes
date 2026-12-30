module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.BallotCosts

/-!
# Costs of the global and local capacity tests
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch.Costs

open Workspace Workspace.Network Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

open Execution.Overhead

variable {H : ℕ}

def bookFee : Overhead := start+header+start
def readFee (a : Overhead) := bookFee+a+header
def onFee : Overhead := start+awakeFee+start
def admittedFee : Overhead := wordOp input input + onFee + 7
def fanFee : Overhead := start+fromKey lookupFee+start
def pigmentFee : Overhead := start+dyeFee+start
def denFee : Overhead := wordOp (readFee input) fanFee

def loadFee : Overhead :=
  let u := 4*input+6
  3*input + 4*denFee + 12*u + 7*input + 10*RatesPoly.word u + 7

def allowFee : Overhead := wordOp input fanFee + loadFee + 7 + 5
def screenFee : Overhead := 1 + colors*(allowFee+7)
def invokeFee : Overhead := admittedFee + (wordOp input fanFee + screenFee + 7) + 7

namespace Room

variable (a : Room N Q P w H)
include a

theorem sourceSize : Size H (source N Q P w) start := Size.take _ a.starts

theorem bookSize : Size H (book N Q P w) bookFee :=
  a.sourceSize.chain a.headSize a.starts

theorem wordSize (i : Fin 5) : Size H (wordAt N Q P w i) (readFee input) :=
  a.bookSize.chain (show Size H (Read.word w i) input by rw [Size,Read.word_size]; exact a.storage)
    a.heads

theorem admittedSize (R : ℕ) : Size H (admitted N Q P w R) admittedFee :=
  (Size.le a.storage (show Size H (volume N Q P w) input from Size.take _ (cardWord a.storage))
    (Size.lit a.storage R)).both (a.sourceSize.chain a.awakeSize a.starts)

theorem fanSize : Size H (fanout N Q P w) fanFee :=
  a.sourceSize.chain (a.keySize.chain
    (show Size H (ControlWord.lookup (SeedWires N Q P) Q w) lookupFee from a.lookup_bound)
    a.keyBits) a.starts

theorem pigmentSize : Size H (pigment N Q P w) pigmentFee :=
  a.sourceSize.chain a.dyeSize a.starts

theorem newDenSize : Size H (newDen N Q P w) denFee :=
  Size.mul a.storage (a.wordSize 3) a.fanSize

theorem populationSize (t : Hue Q) : Size H (population N Q P w t) input :=
  Size.take _ (cardWord a.storage)

theorem loadSize (t : Hue Q) :
    Size H (loadTest Q N (population N Q P w t) (newDen N Q P w)) loadFee := by
  refine (size_loadTest _ _ _ _).trans ?_
  change _ ≤ Natural.loadCost H H (denFee H)
  have hp : (population N Q P w t).size ≤ H := a.populationSize t
  have hd : (newDen N Q P w).size ≤ denFee H := a.newDenSize
  have hw := a.storage
  unfold Natural.loadCost guardBits Natural.fee
  gcongr

theorem allowSize (t : Hue Q) : Size H (allow N Q P w t) allowFee :=
  ((Size.lt a.storage (Size.lit a.storage t.val) a.fanSize).both (a.loadSize t)).flip

theorem screenSize : Size H (screen N Q P w) screenFee := by
  refine (size_allOf _ _ (r := allowFee H) a.allowSize).trans ?_
  rw [Address.length,Fintype.card_fin]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ a.spectrum) _

theorem invokeSize (R : ℕ) : Size H (invoke N Q P w R) invokeFee :=
  (a.admittedSize R).both ((Size.lt a.storage (Size.lit a.storage 0) a.fanSize).both a.screenSize)

end Room

end CoulombDynamics.Partition.Window.Dispatch.Costs
