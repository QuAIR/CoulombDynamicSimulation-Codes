module

public import CoulombDynamics.Uniform.Stream.ClockBillTotal

/-!
# Stopping a clustered output at an arbitrary requested cut

To present i cuts, only the first ceiling of i divided by the cluster
size active simulations are run. If the last period is incomplete, a
countdown suppresses the unused phase gates and delimiters. This
countdown is initialized with the requested cut number.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Rotation Returns.Example

variable {α β W : Type} {n m g C L k R d : ℕ} {r : Overhead} {P : Parameters} {ε h a : ℝ}
  {B : Board n m g C L d r} {q : Packet C L d} {i : ℕ}

namespace Cluster

def hold (receive : β → Option α → β) (z : ℕ × β) (x : Option α) : ℕ × β :=
  match z.1 with
  | 0 => z
  | j+1 => (if x.isSome then j+1 else j,receive z.2 x)

theorem hold_zero (receive : β → Option α → β) (u : β) (t : List (Option α)) :
    t.foldl (hold receive) (0,u) = (0,u) := by
  induction t with
  | nil => rfl
  | cons x t ih => exact ih

theorem hold_segment (receive : β → Option α → β) (u : β) (p : List α)
    (t : List (Option α)) (i : ℕ) :
    (p.map some ++ none::t).foldl (hold receive) (i+1,u) =
      t.foldl (hold receive) (i,receive ((p.map some).foldl receive u) none) := by
  induction p generalizing u with
  | nil => rfl
  | cons x p ih => exact ih _

theorem hold_eq (l : Timeline W) (receive : β → Option (Gate W) → β) (u : β) (i : ℕ) :
    ((marked l).foldl (hold receive) (i,u)).2 =
      (marked (l.take i)).foldl receive u := by
  induction l generalizing i u with
  | nil => rw [List.take_nil]; rfl
  | cons z l ih =>
    cases i with
    | zero => rw [hold_zero]; rfl
    | succ i =>
      rw [marked_cons,hold_segment,ih,List.take_succ_cons,marked_cons,
        List.foldl_append,List.foldl_cons]

def periods (i R : ℕ) := (i+R)/(R+1)

theorem periods_le (hi : i ≤ k*(R+1)) : periods i R ≤ k := by
  apply Nat.le_of_lt_succ
  rw [periods,Nat.div_lt_iff_lt_mul (by omega : 0 < R+1),Nat.succ_mul]
  omega

theorem covers (i R : ℕ) : i ≤ periods i R*(R+1) := by
  have h := Nat.mod_add_div (i+R) (R+1)
  have hm := Nat.mod_lt (i+R) (by omega : 0 < R+1)
  rw [periods,Nat.mul_comm]
  omega

end Cluster

namespace Board

def atCut (B : Board n m g C L d r) (R b : ℕ)
    (receive : β → Option (Entry (Extra n m g L r) b) → β)
    (u : β) (q : Packet C L d) (i : ℕ) :=
  (B.periodic R b (Cluster.hold receive) (i,u) q (Cluster.periods i R)).2

theorem atCut_eq (B : Board n m g C L d r) (R b : ℕ)
    (receive : β → Option (Gate (Extra n m g L r)) → β)
    (u : β) (q : Packet C L d) (i : ℕ) :
    B.atCut R b (fun v t => receive v (t.map fun j => (Rotation.read j).gate)) u q i =
    (B.periodic R b (fun z t => Cluster.hold receive z
      (t.map fun j => (Rotation.read j).gate)) (i,u) q (Cluster.periods i R)).2 := by
  have he : Cluster.hold (fun v t => receive v (t.map fun j =>
      (Rotation.read (j : Entry (Extra n m g L r) b)).gate)) =
      fun z t => Cluster.hold receive z (t.map fun j => (Rotation.read (j : Entry (Extra n m g L r) b)).gate) := by
    funext z t
    cases t <;> rfl
  rw [atCut,he]

end Board

theorem Cluster.Produced.cuts (x : Cluster.Produced P h a k R ε B q) :
    let b := FinalTime.operationBits (periodBudget r) L+1
    let G := returnBound (periodBudget r L) n m k P 1
    let gaps := repeatBlock (cluster h a R) k
    ∃ u : Run n m g (r L+1), Encoded b (charge r L) u ∧
      (∀ z ∈ u, 1 ≤ z.gates.length) ∧ RunSpec P B.mode ε gaps G u ∧
      ∀ i ≤ k*(R+1), ∀ {β : Type} (receive : β → Option (Gate (Board.Extra n m g L r)) → β) (v : β),
        B.atCut R b (fun y t => receive y (t.map fun j => (Rotation.read j).gate)) v q i =
          (marked (u.take i)).foldl receive v := by
  obtain ⟨_,l,_,hal,_,_,u,hu,_,_,hen,hed,hpos,hr,_⟩ := x
  refine ⟨u,hen,hpos,hr,?_⟩
  intro i hi β receive v
  have hj := Cluster.periods_le hi
  have hh := Trace.cut _ (B.extended_initial R hj q) (hal _ hj) hu hed
  rw [B.atCut_eq,B.periodic_physical,hh,Cluster.hold_eq,List.take_take,
    min_eq_left (Cluster.covers i R)]

end CoulombDynamics.Uniform.Clock
