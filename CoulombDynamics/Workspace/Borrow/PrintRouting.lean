module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.PrintArithmetic
public import CoulombDynamics.Workspace.Routing.Partition

/-!
# Description height for the in-place routing operations

A guard computes its own predicate, controls the routed Boolean code
once and uncomputes the predicate. The nesting of partitionTree does
not add further controls.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Routing

open Execution Borrow

variable {n m u w b : ℕ} {I X D : Type} [Fintype X] [DecidableEq X]

theorem Guard.compute_printable (g : Guard X m) : Code.Printable 1 g.compute :=
  g.net.xorOut_printable.onWires _

theorem Guard.control_printable (g : Guard X m) {p : Code D} (h : Code.Printable b p) :
    Code.Printable (b+1) (g.control p) := by
  have hc := g.compute_printable.mono (Nat.succ_pos b)
  exact ((hc.onWires _).append (atBit_printable _ _ h)).append (hc.onWires _).inverse

theorem countCode_printable [Fintype I] [Address I] (w : ℕ) (s : I → Guard X m) :
    Code.Printable 2 (countCode w s) :=
  sweep_printable _ (fun i => (s i).control_printable (Network.inPlace_printable _ _))

theorem swap_printable (I : Type) [Fintype I] [Address I] (i j : Fin n) :
    Code.Printable 1 (swap I i j) := by
  unfold swap
  split
  · exact .nil
  exact (swapRows_printable I).onWires _

theorem plane_printable (I : Type) [Fintype I] [Address I] (p : Fin n → Fin n) :
    Code.Printable 1 (plane I p) :=
  Code.Printable.flatMap _ (fun i => swap_printable I i (p i))

theorem selectedPlane_printable (I : Type) [Fintype I] [Address I] (p : Fin n → Fin n)
    (g : Fin n → Guard X m) : Code.Printable 2 (selectedPlane I p g) :=
  Code.Printable.flatMap _ (fun i => (g i).control_printable (swap_printable I i (p i)))

theorem glide_printable [NeZero n] (I : Type) [Fintype I] [Address I] (i : Fin n) :
    Code.Printable 1 (glide I i) :=
  (plane_printable I _).append (plane_printable I _)

theorem slide_printable (g : Fin w → Guard X m) (n : ℕ) [NeZero n] (I : Type) [Fintype I] [Address I] :
    Code.Printable 2 (slide g n I) :=
  sweep_printable _ (fun i => (g i).control_printable (glide_printable I _))

theorem Endpoints.reversal_printable (e : Endpoints X m w) (n : ℕ) [NeZero n]
    (I : Type) [Fintype I] [Address I] : Code.Printable 2 (e.reversal n I) := by
  have hs := slide_printable e.center n I
  exact ((hs.append (selectedPlane_printable I _ _)).append
    (selectedPlane_printable I _ _)).append hs.inverse

theorem cross_printable (n : ℕ) [NeZero n] (w u : ℕ) (I : Type) [Fintype I] [Address I] :
    Code.Printable 2 (cross n w u I) :=
  (((leftRun w u).reversal_printable n I).append ((rightRun w u).reversal_printable n I)).append
    ((bothRuns w u).reversal_printable n I)

theorem capture_printable {L R : Type} [Fintype L] [Address L] [Fintype R] [Address R] (s : L → Guard X m)
    (t : R → Guard X m) (w : ℕ) : Code.Printable 2 (capture s t w) :=
  ((countCode_printable (w+1) s).onWires _).append ((countCode_printable (w+1) t).onWires _)

theorem fuse_printable [NeZero n] (s : Fin u → Guard X m) (t : Fin (n-u) → Guard X m)
    (w : ℕ) (I : Type) [Fintype I] [Address I] : Code.Printable 2 (fuse (n:=n) s t w I) := by
  have hr := capture_printable s t w
  exact ((hr.onWires _).append ((cross_printable n w u I).onWires _)).append
    (hr.onWires _).inverse

theorem partitionTree_printable (w : ℕ) (I : Type) [Fintype I] [Address I] (k n : ℕ)
    (s : Fin n → Guard X m) : Code.Printable 2 (partitionTree w I k n s) := by
  induction k generalizing n with
  | zero => exact .nil
  | succ k ih =>
    rw [partitionTree]
    split
    · let _ : NeZero n := ⟨by omega⟩
      exact (((ih _ _).onWires _).append ((ih _ _).onWires _)).append
        (fuse_printable (n:=n) _ _ w I)
    exact .nil

theorem partition_printable (w : ℕ) (I : Type) [Fintype I] [Address I] (s : Fin n → Guard X m) :
    Code.Printable 2 (partition w I s) :=
  partitionTree_printable _ _ _ _ _

end CoulombDynamics.Workspace.Routing
