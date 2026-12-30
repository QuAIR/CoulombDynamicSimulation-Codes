module

public import CoulombDynamics.Partition.Window
public import CoulombDynamics.Partition.FastTransit

/-!
# Equality of physical rows at numerical access

The row comparison is computed field by field. At a tagged routing
port even that comparison is unnecessary once the address bits have
been computed. The port below takes no equality oracle.
-/

@[expose] public section
namespace CoulombDynamics.Partition

open Execution Workspace Workspace.Routing CoulombDynamics.Uniform
set_option synthInstance.maxSize 2048

namespace Window

/-- Decide equality by the physical fields, independently of the
typeclass search budget chosen by the calling module. -/
def rowEq (w m g : ℕ) : DecidableEq (Row w m g) := by
  letI : DecidableEq (Header w) := inferInstance
  letI : DecidableEq (Position w) := inferInstance
  letI : DecidableEq (RecordWires m g) := inferInstance
  letI : DecidableEq (Position w ⊕ RecordWires m g) := inferInstance
  letI : DecidableEq (Bool × (Position w ⊕ RecordWires m g)) := inferInstance
  exact inferInstanceAs (DecidableEq (Header w ⊕ (Bool × (Position w ⊕ RecordWires m g))))

def sameRow {w m g : ℕ} (x y : Row w m g) : Bool :=
  @decide (x = y) (rowEq w m g x y)

theorem sameRow_eq {w m g : ℕ} (x y : Row w m g) [d : DecidableEq (Row w m g)] :
    sameRow x y = @decide (x = y) (d x y) := by
  rw [Subsingleton.elim d (rowEq w m g)]
  rfl

theorem rowEq_unique (w m g : ℕ) (d : DecidableEq (Row w m g)) :
    d = rowEq w m g := Subsingleton.elim _ _

end Window

noncomputable section

namespace Transit

variable {S T : Type} {k : ℕ} [Fintype S] [Address S] [Fintype T] [Address T]
    (e : (S ⊕ T) ↪ Index (k+1))

def directTags (I : Type) [Fintype I] [Address I] (w : ℕ)
    (u : Bits (Exchange.Wires k w I)) :=
  arithmeticTags e I w u

theorem directTags_eq (f : T → ℕ) (I : Type) [Fintype I] [Address I] [DecidableEq I]
    (w : ℕ) (u : Bits (Exchange.Wires k w I)) (hu : literal e f w I = u) :
    (cursor_annotated e f I w u hu).port.ask = (directTags e I w u).port.ask := by
  rw [← cursorArithmetic_eq e f I w u hu]
  rfl

end Transit
end
end CoulombDynamics.Partition
