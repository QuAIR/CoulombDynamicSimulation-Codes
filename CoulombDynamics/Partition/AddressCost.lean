module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.ScreenCosts

/-!
# Polynomial budgets for addresses and child counts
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

def lowerFee : Overhead := wordOp input (readFee input)
def widthFee : Overhead := wordOp (readFee input) fanFee
def neededFee : Overhead := invokeFee + wordOp (readFee input) (wordOp fanFee widthFee) + 7
def formFee : Overhead := choice neededFee (wordOp (wordOp lowerFee (readFee input)) input) input input
def selectFee (i : Overhead) :=
  input + colors * (wordOp input i + input + input^2 + 28*input + 1)
def destFee : Overhead := wordOp (wordOp lowerFee (wordOp pigmentFee widthFee)) (selectFee pigmentFee)
def parcelFee : Overhead := choice (invokeFee + readFee 1 + 7) destFee input input
def coordFee : Overhead := wordOp (readFee input) widthFee

namespace Room

variable (a : Room N Q P w H)
include a

theorem selectSize {I : Type} [Fintype I] [DecidableEq I] {f : WordNet I w} {u : Overhead}
    (hf : Size H f u) {v : Hue Q → WordNet I w} (hv : ∀ t, Size H (v t) input) :
    Size H (selectHue f v) (selectFee u) := by
  have hs := Partition.Row.size_choose (fun i : Hue Q => eqv (Natural.literal _ w i.val) f)
    v (Address.entries _) (a := wordOp input u H) (b := H)
    (fun i => Size.eq a.storage (Size.lit a.storage i.val) hf) hv
  rw [Address.length,Fintype.card_fin,Fintype.card_fin] at hs
  refine hs.trans ?_
  change _ ≤ H+colors H*(wordOp input u H+H+H^2+28*H+1)
  have hw := a.storage
  have hc := a.spectrum
  gcongr

theorem lowerSize : Size H (lowerWord N Q P w) lowerFee :=
  Size.sub a.storage (show Size H (upperWord N Q P w) input from Size.take _ (cardWord a.storage))
    (a.wordSize 1)

theorem widthSize : Size H (childWidth N Q P w) widthFee :=
  Size.div a.storage (a.wordSize 1) a.fanSize

theorem neededSize (R : ℕ) : Size H (needed N Q P w R) neededFee :=
  (a.invokeSize R).both
    (Size.lt a.storage (a.wordSize 0) (Size.mul a.storage a.fanSize a.widthSize))

theorem formSize (R : ℕ) : Size H (formAddress N Q P w R) formFee :=
  (a.neededSize R).choose (Size.plus a.storage (Size.plus a.storage a.lowerSize (a.wordSize 0))
    (Size.lit a.storage 1)) (Size.lit a.storage 0) (cardWord a.storage)

theorem destinationSize : Size H (destination N Q P w) destFee :=
  Size.plus a.storage (Size.plus a.storage a.lowerSize
    (Size.mul a.storage a.pigmentSize a.widthSize))
    (a.selectSize a.pigmentSize (v := rankWord N Q P w) (fun _ => Size.take _ (cardWord a.storage)))

theorem parcelSize (R : ℕ) : Size H (parcelAddress N Q P w R) parcelFee :=
  ((a.invokeSize R).both (a.bookSize.chain
    (show Size H (Read.used w) 1 by rw [Size,Read.used_size]; exact le_rfl)
    a.heads)).choose a.destinationSize (Size.lit a.storage 0) (cardWord a.storage)

theorem subslotSize : Size H (subslot N Q P w) coordFee :=
  Size.mod a.storage (a.wordSize 0) a.widthSize

theorem numberSize : Size H (number N Q P w) coordFee :=
  Size.div a.storage (a.wordSize 0) a.widthSize

theorem childrenSize : Size H (children N Q P w) (selectFee coordFee) :=
  a.selectSize a.numberSize a.populationSize

end Room

end CoulombDynamics.Partition.Window.Dispatch.Costs
