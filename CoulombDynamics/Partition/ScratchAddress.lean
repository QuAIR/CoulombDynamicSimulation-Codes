module

public import CoulombDynamics.Partition.CompactExtent
public import CoulombDynamics.Partition.SortAddress

/-!
# Address maps for the three blocks of local workspace

Each equivalence below has an arithmetic extent by construction, with
the original order on the data and on both sort histories. Hence the
same offsets are obtained in the forward and reverse readers. No
global change of the address instances is required.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution ColorWord
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable {N Q P S R w m g : ℕ}

@[instance_reducible]
def resize (X : Type) [Address X] (n : ℕ) (e : n = Address.extent X) : Address X :=
  ⟨n,Address.key.trans (finCongr e.symm)⟩

theorem resize_eq (X : Type) [Address X] (n : ℕ) (e : n = Address.extent X) :
    resize X n e = (inferInstance : Address X) := by
  subst n
  rfl

@[instance_reducible]
def headAddress (Q S w : ℕ) : Address (Parallel.Work (Head.roots Q S w)) :=
  resize _ (smallHead Q S w) (smallHead_eq ..)

theorem headAddress_eq (Q S w : ℕ) :
    headAddress Q S w = (inferInstance : Address (Parallel.Work (Head.roots Q S w))) :=
  resize_eq ..

@[instance_reducible]
def leafAddress (Q S w m g L : ℕ) :
    Address (LeafTransfer.Scratch (LeafTransfer.levels S Q) S Q w m g (Fin L)) :=
  letI : Address (Parallel.Work (LeafKey.program Q S w)) :=
    resize _ _ (leaf_memory Q S w).symm
  letI : Address (Exchange.Wires (LeafTransfer.levels S Q) (2*w) (Row w m g)) :=
    Exchange.arithmetic _ _ _
  inferInstanceAs (Address (LeafTransfer.Keys S w ⊕ LeafTransfer.Windows S Q w m g ⊕
    (Fin S × Fin L) ⊕ Parallel.Work (LeafKey.program Q S w) ⊕
    Exchange.Wires (LeafTransfer.levels S Q) (2*w) (Row w m g)))

theorem leafAddress_eq (Q S w m g L : ℕ) :
    leafAddress Q S w m g L =
      (inferInstance : Address (LeafTransfer.Scratch (LeafTransfer.levels S Q) S Q w m g (Fin L))) := by
  unfold leafAddress
  rw [resize_eq,Exchange.arithmetic_eq]
  rfl

theorem leafAddress_count (Q S w m g L : ℕ) :
    (leafAddress Q S w m g L).extent = smallLeaf Q S w m g L := rfl

abbrev LoadAux (N Q P R m g : ℕ) [NeZero S] (hw : S ≤ 2^w) :=
  (Parallel.Work (Dispatch.plan N Q P w R hw) ⊕
    Exchange.Wires (Transit.rankBits S R) w (Header w)) ⊕
    Exchange.Wires (Transit.rankBits S R) w (Parcel w m g)

@[instance_reducible]
def loadAddress (N Q P R m g : ℕ) [NeZero S] (hw : S ≤ 2^w) :
    Address (LoadAux N Q P R m g hw) :=
  letI : Address (Parallel.Work (Dispatch.plan N Q P w R hw)) :=
    resize _ _ (Dispatch.plan_memory N Q P w R hw).symm
  letI : Address (Exchange.Wires (Transit.rankBits S R) w (Header w)) :=
    Exchange.arithmetic _ _ _
  letI : Address (Exchange.Wires (Transit.rankBits S R) w (Parcel w m g)) :=
    Exchange.arithmetic _ _ _
  inferInstanceAs (Address ((Parallel.Work (Dispatch.plan N Q P w R hw) ⊕
    Exchange.Wires (Transit.rankBits S R) w (Header w)) ⊕
    Exchange.Wires (Transit.rankBits S R) w (Parcel w m g)))

theorem loadAddress_eq (N Q P R m g : ℕ) [NeZero S] (hw : S ≤ 2^w) :
    loadAddress N Q P R m g hw =
      (inferInstance : Address (LoadAux N Q P R m g hw)) := by
  unfold loadAddress
  rw [resize_eq,Exchange.arithmetic_eq,Exchange.arithmetic_eq]
  rfl

theorem loadAddress_count (N Q P R m g : ℕ) [NeZero S] (hw : S ≤ 2^w) :
    (loadAddress N Q P R m g hw).extent = smallLoad N Q P S R w m g := rfl

end CoulombDynamics.Partition.Window.Driver