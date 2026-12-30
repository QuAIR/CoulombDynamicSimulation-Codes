module

public import CoulombDynamics.Partition.ExtentProgram
public import CoulombDynamics.Execution.Address

/-!
# Arithmetic size input to the width cache

Only the shapes of interfaces are used. No label, gate, leaf program,
child subtree, or enumeration of occupied wires is part of this input.
Each call contributes its middle register and three local scratch spaces.
The two forward targets have the same width.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution Schedule ColorWord Procedure
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable {N Q P H S R m g w : ℕ} {leaf : Overhead}

def branchMem (N Q P R m g : ℕ) [NeZero S] (h : S ≤ 2^w) :=
  let k := Transit.rankBits S R
  Address.extent (Dispatch.Work Q S R w m g) +
    (Address.extent (Parallel.Work (Dispatch.plan N Q P w R h)) +
      Address.extent (Exchange.Wires k w (Header w)) +
      Address.extent (Exchange.Wires k w (Parcel w m g)))

theorem branchMem_eq (N Q P R m g : ℕ) [NeZero S] (hw : S ≤ 2^w) :
    branchMem N Q P R m g hw =
      (Dispatch.call N Q P hw (Procedure.nil (Array R w m g))).space := by
  simp only [branchMem,← Address.card_eq,Dispatch.call,Dispatch.applyCall,
    Dispatch.kernel,Dispatch.load,space_allocate,space_bracket,space_serial,space_placed,
    space_nil,space_quick,Nat.add_zero]
  rfl

def numericSpace (C : Driver leaf N Q P H m g w) (warm S : ℕ) :=
  if h : 0 < S ∧ S ≤ 2*N then
    letI : NeZero S := ⟨h.1.ne'⟩
    let f := branchMem N Q P (nextF Q warm S) m g (C.small h.2).le
    let i := branchMem N Q P (nextI Q warm S) m g (C.small h.2).le
    Address.extent (LeafTransfer.Scratch (LeafTransfer.levels S Q) S Q w m g (Fin (leaf H))) +
      (Address.extent (Keys N Q P S) +
        (Address.extent (Parallel.Work (Head.roots Q S w)) + (2*f+i)))
  else 0

theorem numericSpace_eq (C : Driver leaf N Q P H m g w) :
    C.numericSpace = C.localSpace := by
  funext warm S
  unfold numericSpace localSpace
  split
  · simp only [branchMem_eq,← Address.card_eq,pair,nodeStage,rounds,
      space_allocate,space_serial,space_bracket,space_recovery]
    rfl
  rfl

/-- All control data of the lookup are shared across leaf programs. -/
theorem numericSpace_same (C D : Driver leaf N Q P H m g w) :
    C.numericSpace = D.numericSpace := rfl

end CoulombDynamics.Partition.Window.Driver