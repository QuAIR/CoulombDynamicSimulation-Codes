module

public import CoulombDynamics.Partition.Dispatch
public import CoulombDynamics.Partition.MoveStage
public import CoulombDynamics.Partition.PhaseColumns
public import CoulombDynamics.Partition.Placed

/-!
# Wiring the instructions and the two exchanges to the child array

The header exchange runs first. It leaves the address field zero on
every child row. The payload exchange fills this field together with
both record positions.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Execution Workspace Workspace.Routing ColorWord ControlWord
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 460000

variable {N Q P S R w m g k : ℕ}

abbrev Work (Q S R w m g : ℕ) := (Fin S × Output Q w) ⊕ Array R w m g
abbrev Space (N Q P S R w m g : ℕ) := Register N Q P S w m g ⊕ Work Q S R w m g

def reader : ((Fin S × Input N Q P w) ⊕ Fin S × Output Q w) ↪ Space N Q P S R w m g where
  toFun
    | .inl (i,.inl a) => .inl (.inl (i,.inl a))
    | .inl (i,.inr b) => .inl (.inr (i,sense _ _ b))
    | .inr c => .inr (.inl c)
  inj' := by
    rintro (⟨i,a|b⟩|c) (⟨j,a'|b'⟩|c') h <;> simp_all

def formPort : Transit.Ports (Fin S) (Fin R) (Header w) w ↪ Space N Q P S R w m g where
  toFun
    | .inl (i,a) => .inr (.inl (i,.inl a))
    | .inr (.inl (i,b)) => .inr (.inl (i,.inr (.inr (.inl b))))
    | .inr (.inr (j,c)) => .inr (.inr (j,.inl c))
  inj' := by
    rintro (⟨i,a⟩|⟨i,a⟩|⟨i,a⟩) (⟨j,b⟩|⟨j,b⟩|⟨j,b⟩) h <;> simp_all

def parcelPort : Transit.Ports (Fin S) (Fin R) (Parcel w m g) w ↪ Space N Q P S R w m g where
  toFun
    | .inl (i,a) => .inr (.inl (i,.inr (.inl a)))
    | .inr (.inl (i,b)) => .inl (.inl (i,parcel b))
    | .inr (.inr (j,c)) => .inr (.inr (j,parcel c))
  inj' := by
    rintro (⟨i,a⟩|⟨i,a⟩|⟨i,a⟩) (⟨j,b⟩|⟨j,b⟩|⟨j,b⟩) h <;> simp_all

def phasePort : PhaseBits S (innerCount Q) ↪ Space N Q P S R w m g where
  toFun i := .inr (.inl (i.1,.inr (.inr (.inr i.2))))
  inj' := by rintro ⟨i,a⟩ ⟨j,b⟩ h; simp_all

def childPort : Array R w m g ↪ Space N Q P S R w m g :=
  Function.Embedding.inr.trans Function.Embedding.inr

abbrev Pads (k S R : ℕ) := (Fin S ⊕ Fin R) ↪ Index (k+1)

variable (m g : ℕ) (p : Plan N Q P S w) (e : Pads k S R)

def write : Procedure (Space N Q P S R w m g) := Procedure.readInto p reader

def forms (N Q P w : ℕ) : Procedure (Space N Q P S R w m g) :=
  Transit.moveStage formPort e Fin.val

def parcels (N Q P w : ℕ) : Procedure (Space N Q P S R w m g) :=
  Transit.moveStage parcelPort e Fin.val

def load := ((write (R := R) m g p).serial (forms m g e N Q P w)).serial (parcels m g e N Q P w)

def signList (N Q P S R w m g : ℕ) : Program (Space N Q P S R w m g) :=
  Program.onWires phasePort (phases S (innerCount Q))

def kernel (N Q P S : ℕ) (c : Procedure (Array R w m g)) :=
  (Procedure.place childPort c).serial (Procedure.quick (signList N Q P S R w m g))

def applyCall (c : Procedure (Array R w m g)) :=
  ((load m g p e).bracket (kernel m g N Q P S c)).allocate

end CoulombDynamics.Partition.Window.Dispatch
