module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.PrefixWalk
public import CoulombDynamics.Partition.Scan
public import CoulombDynamics.Uniform.Stream.TaggedIndex

/-!
# Producing a labelled prefix scan in the order of the physical walk
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Routing

open Execution Borrow CoulombDynamics.Uniform

set_option synthInstance.maxSize 4096

variable {A D U W I : Type} [Fintype A] [Address A] [Fintype D] [Address D] [Fintype I] [Address I] {n r w : ℕ}

def across_annotated (n : ℕ) (e : I → U ↪ W) (p : I → Code U)
    (h : ∀ i, (p i).length ≤ r) (hn : Fintype.card I ≤ n)
    (a : ∀ i, Code.Labelled w (p i)) : Annotated w (acrossWalk n e p h hn).code :=
  Annotated.scanAt n (fun i => Code.onWires (e i) (p i))
    (fun i => (Code.length_onWires _ _).le.trans (h i)) hn (fun i => (a i).onWires _)

def copy_annotated (D : Type) [Fintype D] [Address D] : Annotated 1 (copyWalk D).code :=
  across_annotated _ twins (fun _ => xorBit (.inr ()) (.inl ()) (by simp))
    (r:=1) (fun _ => le_rfl) le_rfl (fun _ => xorBit_labelled _ _ _)

def swap_annotated (D : Type) [Fintype D] [Address D] : Annotated 1 (swapWalk D).code :=
  across_annotated _ twins (fun _ => swapBits (.inl ()) (.inr ()))
    (fun _ => swapBits_length _ _) le_rfl (fun _ => swapBits_labelled _ _)

def xor_annotated {p : Code (D ⊕ U)} {d z : ℕ} (x : Walk n r d p)
    (h : Fintype.card D ≤ z*n) (a : Annotated 1 x.code) :
    Annotated 1 (xorWalk x h).code :=
  ((a.embed live).append ((copy_annotated D).embed save)).append (a.embed live).adjoint

variable [DecidableEq A] (p : Network (A ⊕ A) A)

def level_annotated (n r : ℕ) [NeZero n] : Annotated 1 (levelWalk p n r).code :=
  let a := (copy_annotated (Block n A)).embed (copyAt p n)
  let b := across_annotated n (combineAt p r) (fun i => jointCode p (r ≤ i.val))
    (fun _ => joint_length p _) (Fintype.card_fin n).le (fun _ => jointCode_labelled p _)
  let c := (swap_annotated (Block n A)).embed (nextAt p n)
  (a.append b).append c

def levels_annotated (n : ℕ) [NeZero n] (l : List ℕ) : Annotated 1 (levelsWalk p n l).code :=
  Annotated.loop (f:=fun i : Fin l.length =>
    ((levelWalk p n (l.get i)).embed (historyAt i)).code)
    (fun i => (level_annotated p n (l.get i)).embed (historyAt i))

def prefix_annotated (n k : ℕ) [NeZero n] : Annotated 1 (prefixWalk p n k).code :=
  xor_annotated (levelsWalk p n (steps k))
    (show Fintype.card (Block n A) ≤ Fintype.card A * n by simp [Block,mul_comm])
    (levels_annotated p n (steps k))

end CoulombDynamics.Workspace.Routing
