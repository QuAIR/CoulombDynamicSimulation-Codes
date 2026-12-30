module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.LabelShift
public import CoulombDynamics.Workspace.Routing.PartitionWalk

/-!
# Issuing the digits of the in-place partition procedure
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Routing.Passes

open Execution CoulombDynamics.Uniform

set_option synthInstance.maxSize 4096

variable {n u m w : ℕ} {X J : Type} [Fintype X] [DecidableEq X]

def cross_annotated (n : ℕ) [NeZero n] (w u : ℕ) (I : Type) [Fintype I] [Address I] :
    Annotated 2 (crossWalk n w u I).code :=
  ((reversal_annotated (leftRun w u) n I).append (reversal_annotated (rightRun w u) n I)).append
    (reversal_annotated (bothRuns w u) n I)

def count_annotated [Fintype J] [Address J] (w : ℕ) (s : J → Guard X m) (hn : Fintype.card J ≤ n) :
    Annotated 2 (count w s hn).code :=
  Annotated.scanAt _ (fun i => tick w (s i)) (fun _ => tick_length _ _) hn
    (fun i => (s i).control_labelled (Network.inPlace_labelled _ _))

def counts_annotated (s : Fin u → Guard X m) (t : Fin (n-u) → Guard X m) (hu : u ≤ n)
    (w : ℕ) : Annotated 2 (counts s t hu w).code :=
  ((count_annotated (n:=n) (w+1) s (by simpa using hu)).embed (registerAt false)).append
    ((count_annotated (n:=n) (w+1) t (by simp)).embed (registerAt true))

def merge_annotated [NeZero n] (s : Fin u → Guard X m) (t : Fin (n-u) → Guard X m)
    (hu : u ≤ n) (w : ℕ) (I : Type) [Fintype I] [Address I] : Annotated 2 (merge s t hu w I).code :=
  let a := (counts_annotated s t hu w).embed (Function.Embedding.inr (α:=Fin n × I))
  (a.append ((cross_annotated n w u I).embed middleAt)).append a.adjoint

def node_annotated (s : Fin n → Guard X m) (w : ℕ) (I : Type) [Fintype I] [Address I] (v : Segment n) :
    Annotated 2 (node s w I v).code := by
  unfold node
  split
  · let _ : NeZero v.width := ⟨by omega⟩
    let h := halfBound v.width
    let f := s ∘ v.addr
    exact (merge_annotated (n:=v.width) (f ∘ firstAt h) (f ∘ lastAt h) h w I).embed
      (subarray v.addr)
  exact Annotated.leaf .nil

def divide_annotated (s : Fin n → Guard X m) (w : ℕ) (I : Type) [Fintype I] [Address I] (h : n ≤ 2^w) :
    Annotated 2 (divide s w I h).code :=
  Annotated.loop
    (f:=fun j : Fin (n-1) => (node s w I (Segment.locate w (Segment.full n) j.val)).code)
    (fun _ => node_annotated s w I _)

end CoulombDynamics.Workspace.Routing.Passes
