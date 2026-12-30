module

public import CoulombDynamics.Uniform.Stream.PacedClusterPort

/-!
# Exact stopping inside a cluster

The final counter is clipped to the number of remaining requested cuts.
Its body makes two callbacks, one gate and one delimiter. No unused tail
of the final cluster is traversed.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Rotation Rotation.Interpreter

namespace Cluster

variable {α β : Type}

def issuePair (receive : β → Option α → β) (x : α) (u : ℕ × β) : ℕ × β :=
  (u.1-1,receive (receive u.2 (some x)) none)

def clipped (receive : β → Option α → β) (x : α) (k : ℕ) (u : ℕ × β) :=
  (issuePair receive x)^[min k u.1] u

theorem clipped_eq (receive : β → Option α → β) (x : α) (k : ℕ) (u : ℕ × β) :
    clipped receive x k u =
      (fun z => hold receive (hold receive z (some x)) none)^[k] u := by
  induction k generalizing u with
  | zero => rw [clipped,min_eq_left (Nat.zero_le _)]; rfl
  | succ k ih =>
    rcases u with ⟨_|j,t⟩
    · rw [Function.iterate_succ_apply,← ih]
      simp [hold,clipped]
    rw [Function.iterate_succ_apply,← ih]
    change (issuePair receive x)^[min (k+1) (j+1)] (j+1,t) =
      (issuePair receive x)^[min k j] (issuePair receive x (j+1,t))
    rw [show min (k+1) (j+1) = min k j + 1 by omega,Function.iterate_succ_apply]

theorem clipped_remaining (receive : β → Option α → β) (x : α) (k : ℕ) (u : ℕ × β) :
    (clipped receive x k u).1 = u.1 - k := by
  have aux (m : ℕ) : ((issuePair receive x)^[m] u).1 = u.1 - m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',issuePair]
      simp only [ih]
      omega
  rw [clipped,aux]
  omega

theorem live_period {i R j : ℕ} (h : j < periods i R) : j*(R+1) < i := by
  have := (Nat.le_div_iff_mul_le (by omega : 0 < R+1)).mp
    (show j+1 ≤ (i+R)/(R+1) from h)
  rw [Nat.succ_mul] at this
  omega

end Cluster

namespace Board

open Cluster

variable {n m g C L d : ℕ} {r : Overhead} {β : Type}

def shortForward (R b : ℕ) (receive : β → Option (Entry (Extra n m g L r) b) → β)
    (u : ℕ × β) : Option (Label n m g L r) → ℕ × β
  | some x => hold receive u (some (Bank.render (charge r L) b (encodeTag (extend x))))
  | none => Cluster.clipped receive (Bank.render (charge r L) b
      (encodeTag (phase n m g (r L) (charge r L)))) (R+1) u

theorem shortForward_eq (R b : ℕ) (receive : β → Option (Entry (Extra n m g L r) b) → β) :
    shortForward R b receive =
      forward R (fun v t => hold receive v
        (t.map fun j => Bank.render (charge r L) b (encodeTag j))) := by
  funext u x
  cases x with
  | none => rw [shortForward,clipped_eq]; rfl
  | some => rfl

theorem shortForward_gate (R b : ℕ) (receive : β → Option (Entry (Extra n m g L r) b) → β)
    (j : ℕ) (u : β) (x : Label n m g L r) :
    shortForward R b receive (j+1,u) (some x) = (j+1,receive u
      (some (Bank.render (charge r L) b (encodeTag (extend x))))) := rfl

theorem shortForward_preserve (R b : ℕ)
    (receive : β → Option (Entry (Extra n m g L r) b) → β)
    (u : ℕ × β) (x : Label n m g L r) :
    (shortForward R b receive u (some x)).1 = u.1 := by
  rcases u with ⟨_|_,_⟩ <;> rfl

variable (B : Board n m g C L d r) (hn : 1 ≤ n)

def pacedAtCut (R b : ℕ) (receive : β → Option (Entry (Extra n m g L r) b) → β)
    (u : β) (q : Packet C L d) (i : ℕ) :=
  ((fun v => B.pacedNext hn (shortForward R b receive) v q)^[periods i R] (0,i,u)).2.2

theorem pacedAtCut_eq (R b : ℕ) (receive : β → Option (Gate (Extra n m g L r)) → β)
    (u : β) (q : Packet C L d) (i : ℕ) :
    B.pacedAtCut hn R b (fun v t => receive v (t.map fun j => (Rotation.read j).gate)) u q i =
      (B.pacedPeriodic hn R b (fun z t => hold receive z
        (t.map fun j => (Rotation.read j).gate)) (i,u) q (periods i R)).2 := by
  have he : hold (fun v t => receive v (t.map fun j =>
      (Rotation.read (j : Entry (Extra n m g L r) b)).gate)) =
      fun z t => hold receive z (t.map fun j => (Rotation.read (j : Entry (Extra n m g L r) b)).gate) := by
    funext z t
    cases t <;> rfl
  rw [pacedAtCut,shortForward_eq,he]
  rfl

theorem remaining (R b : ℕ) (receive : β → Option (Entry (Extra n m g L r) b) → β)
    (u : ℕ × β) (q : Packet C L d) (z : ℕ) :
    (B.pacedNext hn (shortForward R b receive) (z,u) q).2.1 = u.1 - (R+1) := by
  have h (es : List (Report n m g L r)) (y : ℕ × β) :
      (es.foldl (fun v e => shortForward R b receive v (some (B.periodTag hn e))) y).1 = y.1 := by
    induction es generalizing y with
    | nil => rfl
    | cons e es ih => rw [List.foldl_cons,ih,shortForward_preserve]
  simp only [pacedNext,next,Stream.Port.relay,Stream.Port.read_eq,Stream.Port.pump_eq,Stream.Cursor.serve_eq]
  rw [shortForward,clipped_remaining,h]

theorem positive_counter (R b : ℕ)
    (receive : β → Option (Entry (Extra n m g L r) b) → β) (u : β) (q : Packet C L d)
    (i j : ℕ) (hj : j < periods i R) :
    let z := (fun v => B.pacedNext hn (shortForward R b receive) v q)^[j] (0,i,u)
    z.2.1 = i - j*(R+1) ∧ 0 < z.2.1 := by
  have he (a : ℕ) :
      ((fun v => B.pacedNext hn (shortForward R b receive) v q)^[a] (0,i,u)).2.1 =
        i - a*(R+1) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Function.iterate_succ_apply']
      exact (B.remaining hn R b receive _ q _).trans (by rw [ih,Nat.succ_mul]; omega)
  exact ⟨he j,(he j).symm ▸ Nat.sub_pos_of_lt (live_period hj)⟩

end Board
end CoulombDynamics.Uniform.Clock
