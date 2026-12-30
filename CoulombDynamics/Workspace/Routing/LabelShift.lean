module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.LabelArithmetic
public import CoulombDynamics.Workspace.Routing.ShiftWalk
public import CoulombDynamics.Uniform.Stream.TaggedIndex

/-!
# Routing shifts from labelled guard and swap operations
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Routing

open Execution Borrow CoulombDynamics.Uniform

set_option synthInstance.maxSize 4096

variable {n m u w b : ℕ} {I X D : Type} [Fintype X] [DecidableEq X]

def Guard.compute_labelled (g : Guard X m) : Code.Labelled 1 g.compute :=
  g.net.xorOut_labelled.onWires _

def Guard.control_labelled (g : Guard X m) {p : Code D} (h : Code.Labelled b p) :
    Code.Labelled (b+1) (g.control p) := by
  let hc := g.compute_labelled.mono (Nat.succ_pos b)
  exact ((hc.onWires _).append (atBit_labelled _ _ h)).append (hc.onWires _).inverse

def swap_labelled (I : Type) [Fintype I] [Address I] (i j : Fin n) :
    Code.Labelled 1 (swap I i j) := by
  unfold swap
  split
  · exact .nil
  exact (swapRows_labelled I).onWires _

namespace Passes

variable {W : Type} {r d : ℕ}

def planePass_annotated (c : Fin n) (p : Fin n → Fin n) (he : p = fun i => c-i)
    (f : Fin n → Code W) (hf : ∀ i, (f i).length ≤ r)
    (a : ∀ i, Code.Labelled b (f i)) : Annotated b (planePass c p he f hf).code :=
  Annotated.loop (f:=fun j => Stream.leaf (f (leaders c j)))
    (fun j => Annotated.leaf (a (leaders c j)))

def plane_annotated (I : Type) [Fintype I] [Address I] (c : Fin n) : Annotated 1 (planeWalk I c).code :=
  planePass_annotated c _ rfl (fun i => swap I i (c-i)) (fun _ => swap_length ..)
    (fun i => swap_labelled I i (c-i))

def glide_annotated [NeZero n] (I : Type) [Fintype I] [Address I] (c : Fin n) :
    Annotated 1 (glideWalk I c).code :=
  (plane_annotated I c).append (plane_annotated I 0)

def active_annotated (n : ℕ) (g : Guard X m) {p : Code D} (x : Walk n r d p)
    (a : Annotated 1 x.code) : Annotated 2 (active n g x).code :=
  let s := ((Annotated.leaf g.compute_labelled).embed
    (Function.Embedding.inr (α:=D))).mono (by decide : 1 ≤ 2)
  (s.append (Annotated.atBit (W:=X ⊕ Pool m) x a (.inr (.inl ())) 1)).append s.adjoint

def shift_annotated (g : Fin w → Guard X m) (n : ℕ) [NeZero n] (I : Type) [Fintype I] [Address I] :
    Annotated 2 (shift g n I).code :=
  Annotated.eachAt (digitStep (n:=n) g I)
    (fun i => active n (g i) (glideWalk I _))
    (fun i => active_annotated n (g i) _ (glide_annotated I _))

def strip_annotated (e : Endpoints X m w) (n : ℕ) [NeZero n] (I : Type) [Fintype I] [Address I] (odd : Bool) :
    Annotated 2 (strip e n I odd).code :=
  planePass_annotated _ _ (turn_reflection odd)
    (fun i : Fin n => (e.test odd i).control (swap I i (turn odd i)))
    (r:=4*endBudget m w+2+15*Fintype.card I)
    (fun i => ((e.test odd i).control_length (swap I i (turn odd i))).trans (by
      have := swap_length I i (turn odd i)
      omega))
    (fun i => (e.test odd i).control_labelled (swap_labelled I i (turn odd i)))

def reversal_annotated (e : Endpoints X m w) (n : ℕ) [NeZero n] (I : Type) [Fintype I] [Address I] :
    Annotated 2 (reverseInterval e n I).code :=
  let x := shift_annotated e.center n I
  ((x.append (strip_annotated e n I false)).append (strip_annotated e n I true)).append x.adjoint

end Passes

end CoulombDynamics.Workspace.Routing
