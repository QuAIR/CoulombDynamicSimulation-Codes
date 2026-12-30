module

public import CoulombDynamics.Partition.SortAddress
public import CoulombDynamics.Workspace.Routing.LabelTransit

/-!
# Closed-form row counters on the initialization pass

Both the starting and ending transfer enumerate the sort histories.
For this potentially long loop the length and the inverse address use
the arithmetic instance. The cast changes the specification only and
does not alter an instruction payload or the port.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Partition

open Execution Workspace Workspace.Routing CoulombDynamics.Uniform

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000

namespace Dock

variable {P I : Type} [Fintype P] [Address P] [Fintype I] [Address I] {k w : ℕ}

def openArithmetic (e : P ↪ Exchange.Wires k w I) (u : Bits (Exchange.Wires k w I)) :
    Annotated 1 (openWalk e u).code :=
  let x := @open_annotated P _ _ _ _ (Exchange.arithmetic k w I) e u
  x.cast (by rw [Exchange.arithmetic_eq])

theorem openArithmetic_eq (e : P ↪ Exchange.Wires k w I) (u : Bits (Exchange.Wires k w I)) :
    openArithmetic e u = open_annotated e u := by
  apply Annotated.unique
  change (@open_annotated P _ _ _ _ (Exchange.arithmetic k w I) e u).code = _
  rw [Exchange.arithmetic_eq]

end Dock

namespace Transit

variable {S T : Type} {k : ℕ} [Fintype S] [Address S] [Fintype T] [Address T]
    (e : (S ⊕ T) ↪ Index (k+1))

def arithmeticTags (I : Type) [Fintype I] [Address I] (w : ℕ)
    (u : Bits (Exchange.Wires k w I)) :=
  let t := (Dock.openArithmetic (slot e) u).mono (by decide : 1 ≤ 2)
  (t.append ((Exchange.apply_annotated k w I).embed Function.Embedding.inr)).append t.adjoint

def cursorArithmetic (f : T → ℕ) (I : Type) [Fintype I] [Address I] [DecidableEq I] (w : ℕ)
    (u : Bits (Exchange.Wires k w I)) (hu : literal e f w I = u) :
    Annotated 2 (cursor e f I w u hu).code :=
  arithmeticTags e I w u

theorem cursorArithmetic_eq (f : T → ℕ) (I : Type) [Fintype I] [Address I] [DecidableEq I] (w : ℕ)
    (u : Bits (Exchange.Wires k w I)) (hu : literal e f w I = u) :
    cursorArithmetic e f I w u hu = cursor_annotated e f I w u hu := by
  unfold cursorArithmetic arithmeticTags
  rw [Dock.openArithmetic_eq]
  rfl

end Transit
end CoulombDynamics.Partition