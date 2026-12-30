module

public import CoulombDynamics.Leaf.ReturnBracket
public import CoulombDynamics.Leaf.Decorated

/-!
# Toggling every stored commutator direction

The wiring depends only on the allocated chain length. It also toggles
unused control bits, avoiding dependence on the selected term.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution

variable {m J j k : ℕ}

def toggleStage : Stage m J → Stage m J := Prod.map id (Prod.map flipBit id)

def toggleChain (x : ChainCoins m J k) : ChainCoins m J k := fun i => toggleStage (x i)

def toggleOpen : OpenCoins m J k → OpenCoins m J k := Prod.map id toggleChain

def toggleTag (x : Tagged m J k) : Tagged m J k :=
  fun i => (flipBit (x i).1,toggleStage (x i).2)

def toggleFlags (x : Fin k → Fin 2) : Fin k → Fin 2 := fun i => flipBit (x i)

@[simp] theorem toggleStage_twice (u : Stage m J) : toggleStage (toggleStage u) = u := by
  simp [toggleStage, Prod.map]

@[simp] theorem toggleTag_twice (u : Tagged m J k) : toggleTag (toggleTag u) = u := by
  funext i
  simp [toggleTag]

theorem push_toggle (x : Band J × Fin 2 × OpenCoins m J k × TransferCoins m) :
    pushStage m J k (Prod.map id (Scaled.togglePair toggleOpen id) x) =
      toggleOpen (pushStage m J k x) := by
  refine Prod.ext rfl ?_
  funext i
  cases i using Fin.cases <;> simp [pushStage,toggleOpen,toggleChain,Scaled.togglePair,toggleStage]

theorem close_toggle (x : Fin 2 × Band J × OpenCoins m J k) :
    closeStage m J k (Prod.map flipBit (Prod.map id toggleOpen) x) =
      toggleChain (closeStage m J k x) := by
  funext i
  cases i using Fin.cases <;> simp [closeStage,toggleOpen,toggleChain,toggleStage]

theorem tag_toggle (x : (Fin j → Fin 2) × Fin 2 × ChainCoins m J (j+1) × Tagged m J k) :
    tagJoin m J j k (Prod.map toggleFlags (Scaled.togglePair toggleChain toggleTag) x) =
      toggleTag (tagJoin m J j k x) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    cases i using Fin.cases <;>
      simp [tagJoin,prependHead,decorate,toggleFlags,toggleTag,Scaled.togglePair,toggleChain]
  | right i => simp [tagJoin,prependHead,toggleTag,Scaled.togglePair]

end CoulombDynamics.Leaf
