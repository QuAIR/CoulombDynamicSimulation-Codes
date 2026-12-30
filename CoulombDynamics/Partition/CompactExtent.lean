module

public import CoulombDynamics.Partition.PlanMemory
public import CoulombDynamics.Workspace.Routing.Wiring

/-!
# Arithmetic dimensions of a physical node

One row of each of the three classical networks suffices. The sort
history uses the triangular number of layers, with no recursive
construction of the comparator sequence. The caller's leaf table is
used only through its numerical budget.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution Schedule ColorWord Workspace
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable {N Q P H S R m g w : ℕ} {leaf : Overhead}

def exchangeSize (k w d : ℕ) :=
  let a := Exchange.wide k w
  let b := 2^(k+1)*(a+d) + Routing.layerCount k * (2^k * Address.extent (Routing.Aux a))
  2^(k+1)*(w+1+d) + (b+b)

theorem exchange_eq (k w : ℕ) (I : Type) [Address I] :
    exchangeSize k w (Address.extent I) = Address.extent (Exchange.Wires k w I) := by
  unfold exchangeSize
  rw [← Routing.sort_count k true]
  rfl

def smallLeaf (Q S w m g L : ℕ) :=
  S*(2*w) + ((S*leafWidth Q)*Address.extent (Row w m g) +
    (S*L + (S*Address.extent (Parallel.Work (LeafKey.program Q 1 w)) +
      exchangeSize (LeafTransfer.levels S Q) (2*w) (Address.extent (Row w m g)))))

theorem smallLeaf_eq (Q S w m g L : ℕ) :
    smallLeaf Q S w m g L =
      Address.extent (LeafTransfer.Scratch (LeafTransfer.levels S Q) S Q w m g (Fin L)) := by
  rw [smallLeaf,← leaf_memory,exchange_eq]
  rfl

def smallHead (Q S w : ℕ) :=
  S * Address.extent (Parallel.Work (Head.roots Q 1 w))

theorem smallHead_eq (Q S w : ℕ) :
    smallHead Q S w = Address.extent (Parallel.Work (Head.roots Q S w)) :=
  (head_memory Q S w).symm

def smallLoad (N Q P S R w m g : ℕ) :=
  let k := Transit.rankBits S R
  (S * Address.extent (Parallel.Work (Dispatch.plan N Q P w R (Dispatch.one_row w))) +
    exchangeSize k w (Address.extent (Header w))) +
    exchangeSize k w (Address.extent (Parcel w m g))

theorem smallLoad_eq (N Q P R m g : ℕ) [NeZero S] (hw : S ≤ 2^w) :
    smallLoad N Q P S R w m g =
      Address.extent ((Parallel.Work (Dispatch.plan N Q P w R hw) ⊕
        Exchange.Wires (Transit.rankBits S R) w (Header w)) ⊕
        Exchange.Wires (Transit.rankBits S R) w (Parcel w m g)) := by
  dsimp only [smallLoad]
  rw [← Dispatch.plan_memory N Q P w R hw,exchange_eq,exchange_eq]
  rfl

def smallBranch (N Q P S R w m g : ℕ) :=
  Address.extent (Dispatch.Work Q S R w m g) + smallLoad N Q P S R w m g

theorem smallBranch_eq (N Q P R m g : ℕ) [NeZero S] (hw : S ≤ 2^w) :
    smallBranch N Q P S R w m g = branchMem N Q P R m g hw := by
  rw [smallBranch,smallLoad_eq N Q P R m g hw]
  rfl

def compactSpace (_C : Driver leaf N Q P H m g w) (warm S : ℕ) :=
  if 0 < S ∧ S ≤ 2*N then
    let f := smallBranch N Q P S (nextF Q warm S) w m g
    let i := smallBranch N Q P S (nextI Q warm S) w m g
    smallLeaf Q S w m g (leaf H) +
      (Address.extent (Keys N Q P S) + (smallHead Q S w + (2*f+i)))
  else 0

theorem compact_eq (C : Driver leaf N Q P H m g w) :
    C.compactSpace = C.numericSpace := by
  funext warm S
  unfold compactSpace numericSpace
  split
  · rename_i h
    let : NeZero S := ⟨h.1.ne'⟩
    have hw := (C.small h.2).le
    simp only [smallLeaf_eq,smallHead_eq,
      smallBranch_eq N Q P (nextF Q warm S) m g hw,
      smallBranch_eq N Q P (nextI Q warm S) m g hw]
  rfl

theorem compactSpace_eq (C : Driver leaf N Q P H m g w) :
    C.compactSpace = C.localSpace := (compact_eq C).trans C.numericSpace_eq

theorem compactSpace_same (C D : Driver leaf N Q P H m g w) :
    C.compactSpace = D.compactSpace := rfl

end CoulombDynamics.Partition.Window.Driver
