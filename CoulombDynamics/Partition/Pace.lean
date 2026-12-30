module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.RowOps
public import CoulombDynamics.Workspace.Routing.LabelPrefix
public import CoulombDynamics.Uniform.Stream.TaggedIndex

/-!
# Streaming schedules for classical networks at a linear work rate
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Workspace Workspace.Routing Execution CoulombDynamics.Uniform
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {I O U V : Type} [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] {n a b c m k : ℕ}

structure Pace (n a : ℕ) (p : Network I O) where
  rate : Rate p n a
  walk : Walk n a a p.body
  tags : Annotated 1 walk.code

namespace Pace

variable {p : Network I O}

def lift (x : Pace n a p) (h : a ≤ b) : Pace n b p :=
  ⟨x.rate.lift h,x.walk.mono le_rfl h h,x.tags⟩

def follow {q : Network O V} (x : Pace n a p) (y : Pace n b q)
    (h : Fintype.card O ≤ n*c) : Pace n (a+b+c+1) (p.thenNet q) where
  rate := (x.rate.compose y.rate h).lift (Nat.le_succ _)
  walk := ((x.walk.embed Network.first).append (y.walk.embed Network.second)).mono
    le_rfl (by omega) (by omega)
  tags := (x.tags.embed Network.first).append (y.tags.embed Network.second)

def pair {q : Network I V} (x : Pace n a p) (y : Pace n b q) :
    Pace n (a+b+1) (p.fork q) where
  rate := (x.rate.fork y.rate).lift (Nat.le_succ _)
  walk := ((x.walk.embed Network.leftBranch).append (y.walk.embed Network.rightBranch)).mono
    le_rfl le_rfl (by omega)
  tags := (x.tags.embed Network.leftBranch).append (y.tags.embed Network.rightBranch)

def clean (x : Pace n a p) (h : Fintype.card O ≤ n*b) :
    Walk n (a+(b+1)*3+1+a+1) (a+3) (Parallel.clean p) := by
  have he : Fintype.card O ≤ b*n := by rwa [Nat.mul_comm]
  exact (((x.walk.embed Network.stage).append (((copyWalk O).scale he).embed Parallel.taps)).append
    (x.walk.embed Network.stage).adjoint).mono le_rfl le_rfl (by omega)

def clean_tags (x : Pace n a p) (h : Fintype.card O ≤ n*b) :
    Annotated 1 (x.clean h).code :=
  ((x.tags.embed Network.stage).append ((copy_annotated O).embed Parallel.taps)).append
    (x.tags.embed Network.stage).adjoint

def rows (n : ℕ) (p : Network I O) (h : p.size ≤ a) :
    Pace n (a+2) (Parallel.rows (Fin n) p) where
  rate := (Parallel.row_rate _ p).lift (h.trans (by omega))
  walk := (acrossWalk n Parallel.port (fun _ : Fin n => p.body)
    (fun _ => p.cost_le.trans h) (Fintype.card_fin n).le).mono le_rfl le_rfl (by omega)
  tags := across_annotated n Parallel.port (fun _ : Fin n => p.body)
    (fun _ => p.cost_le.trans h) (Fintype.card_fin n).le (fun _ => p.labelled)

def constants (I : Type) [Fintype I] [DecidableEq I] (v : Bits O)
    (h : Fintype.card O ≤ n*a) : Pace n ((a+1)*3) (Parallel.constants I v) where
  rate := Parallel.constants_rate _ _ (h.trans (Nat.mul_le_mul_left _ (by omega))) (by omega)
  walk := by
    have he : Fintype.card O ≤ a*n := by rwa [Nat.mul_comm]
    have hu (i : O) : (Parallel.literal (v i)).length ≤ 1 := by simp [Parallel.literal]
    exact ((acrossWalk _ Parallel.literalPort _ hu le_rfl).scale he).mono le_rfl le_rfl (by omega)
  tags := by
    have hu (i : O) : (Parallel.literal (v i)).length ≤ 1 := by simp [Parallel.literal]
    exact across_annotated _ Parallel.literalPort _ hu le_rfl (fun i =>
      load_labelled (S := Empty) (fun _ : Unit => (Source.literal (v i) : Source Empty)))

def permute (e : O ↪ I) (h : Fintype.card O ≤ n*a) :
    Pace n ((a+1)*3) (Parallel.permute e) where
  rate := Parallel.permute_rate _ (h.trans (Nat.mul_le_mul_left _ (by omega))) (by omega)
  walk := by
    have he : Fintype.card O ≤ a*n := by rwa [Nat.mul_comm]
    exact (((copyWalk O).scale he).embed (Function.Embedding.sumMap e
      Function.Embedding.inl)).mono le_rfl le_rfl (by omega)
  tags := (copy_annotated O).embed (Function.Embedding.sumMap e Function.Embedding.inl)

def duplicate (m : ℕ) (x : Pace n a p) :
    Pace n (m*a+a+1) (Parallel.rows (Fin m) p) where
  rate := by
    have hr := Parallel.rows_rate (Fin m) x.rate
    constructor
    · rw [Nat.mul_add,Nat.mul_add]
      apply le_add_right
      apply le_add_right
      simpa only [Fintype.card_fin,Nat.mul_assoc,Nat.mul_left_comm m n] using hr.size
    exact hr.depth.weaken (by omega)
  walk := by
    let l := Address.entries (Fin m)
    have hw := Walk.each l (fun i => Code.onWires (Parallel.port i) p.body)
      (fun i => x.walk.embed (Parallel.port i))
    have hl : l.length = m := by simp [l]
    exact hw.mono le_rfl (by rw [hl]; omega) (by omega)
  tags := by
    exact Annotated.eachAt (fun i => Code.onWires (Parallel.port i) p.body)
      (fun i => x.walk.embed (Parallel.port i)) (fun i => x.tags.embed (Parallel.port i))

end Pace

end CoulombDynamics.Partition
