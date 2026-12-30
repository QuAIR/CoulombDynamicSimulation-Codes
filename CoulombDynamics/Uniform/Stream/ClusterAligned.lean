module

public import CoulombDynamics.Uniform.Stream.ClusterBoard

/-!
# Alignment of period boundaries with output cuts

A prefix of j active requests produces the first j times the cluster
size output segments. The equality holds for the actual gate labels
before rendering, with no assumption about the lengths of the active
gate lists.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Rotation Stream.Cursor

variable {n m g w C L k R d : ℕ} {a : ℝ} {r : Overhead}

namespace Cluster

theorem expand_take (a : ℝ) (R i : ℕ) (l : Run n m g w) :
    expand a R (l.take i) = (expand a R l).take (i*(R+1)) := by
  induction i generalizing l with
  | zero => simp [expand]
  | succ i ih =>
    cases l with
    | nil => simp [expand]
    | cons z l =>
      have he : (group z.gap a R z.gates).length = R+1 := by
        simp only [group,delays,List.length_cons,List.length_replicate]
      rw [List.take_succ_cons,expand,List.flatMap_cons,expand,List.flatMap_cons,
        Nat.succ_mul,Nat.add_comm _ (R+1),← he,List.take_length_add_append,he]
      exact congrArg (group z.gap a R z.gates ++ ·) (ih l)

end Cluster

namespace Board

variable (B : Board n m g C L d r) {q : Packet C L d}

def Aligned (q : Packet C L d) (k R : ℕ) (l : Run n m g (r L+1)) : Prop :=
  ∀ j ≤ k, (B.extended R (List.replicate j q)).map (Option.map interpret) =
    marked (l.take (j*(R+1)))

theorem aligned {l : Run n m g (r L)} (a : ℝ) (R : ℕ)
    (h : ∀ j, (B.symbols ((List.replicate k q).take j)).map (Option.map interpret) =
      marked (l.take j)) :
    B.Aligned q k R (Cluster.expand a R l) := by
  intro j hj
  have hh := B.extended_eq a R (h j)
  rw [Cluster.expand_take,List.take_replicate,min_eq_left hj] at hh
  exact hh

theorem extended_initial (R : ℕ) {j : ℕ} (hj : j ≤ k) (q : Packet C L d) :
    ∃ x, B.extended R (List.replicate k q) = B.extended R (List.replicate j q) ++ x := by
  have he : List.replicate k q = List.replicate j q ++ List.replicate (k-j) q := by
    rw [← List.replicate_add,Nat.add_sub_of_le hj]
  rw [he,extended,B.log_append,List.filterMap_append,List.flatMap_append,List.map_append]
  exact ⟨_,rfl⟩

end Board
end CoulombDynamics.Uniform.Clock
