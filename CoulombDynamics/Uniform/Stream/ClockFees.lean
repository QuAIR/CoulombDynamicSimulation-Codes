module

public import CoulombDynamics.Uniform.Stream.Stamped
public import CoulombDynamics.Uniform.Stream.Allowance
public import CoulombDynamics.Uniform.Stream.VisitCost

/-!
# Per-gate charges for nonempty clock rows
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Board

open Execution Model Returns Returns.Streaming Stream.Cursor

open Rotation Rotation.Interpreter Preparation

variable {n m g C L a : ℕ} {P : Parameters} {r : Overhead}
    (B : Board n m g C L a r) {p : List (Packet C L a)} {gaps : List ℝ}

theorem one_per_row (z : ℕ) (p : List (Packet C L a)) :
    p.length ≤ (B.log z p).length := by
  induction p generalizing z with
  | nil => exact Nat.zero_le _
  | cons q p ih =>
    have hp : 0 < B.reference.rate := by change 0 < Streaming.charge r L + 3; omega
    have hf : 0 < Walk.fuel B.reference.cap B.reference.rate := by
      unfold Walk.fuel
      positivity
    have h : 1 ≤ (events B.reference.cap B.reference.rate (B.row z q)).length := by
      rw [events]
      generalize Walk.fuel B.reference.cap B.reference.rate = j at *
      cases j with
      | zero => omega
      | succ i => simp only [reports,one_ne_zero,↓reduceIte,List.length_cons]; omega
    rw [log,List.length_append,List.length_cons,Nat.add_comm p.length]
    exact Nat.add_le_add h (ih _)

def tickCost := time + portTime + Stamp.ticks + 1

def perVisit (r u : Overhead) :=
  Meter.rate (Clock.burst r) (Streaming.charge r) (Interpreter.precision (portFee r)) u tickCost

def charges (u : Overhead) (e : Report n m g L r) :=
  Meter.pay (paceBits r L) (u L) tickCost e.access (payload e)

def fees (u : Overhead) (p : List (Packet C L a)) :=
  Meter.book (slots C n) (u L+1) ((B.log 0 p).map (charges u))

/-- Pay for the two differences and the two clock input fields at *every*
visit. Each packet has at least one visit, even if its physical simulation
part is empty. Each integer interpreter is charged only on a hit. -/
theorem metered (u : Overhead) (h : B.Priced P gaps p) :
    Meter.Bound (perVisit r u L) (slots C n + (B.log 0 p).length + slots C n) (B.fees u p) := by
  refine Meter.book_bound ?_ (Meter.single (Clock.burst r) (Streaming.charge r)
    (Interpreter.precision (portFee r)) u tickCost L) rfl _
  intro e he
  have hs : ∀ s ∈ payload e, Admitted (Streaming.charge r L) s := by
    intro s hs
    obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp hs
    exact pack_admitted x
  exact Meter.clocked (v:=Clock.burst r) (r:=Streaming.charge r) (L:=L) (h.2.1 _ he) hs
    (Interpreter.precision (portFee r)) u

theorem rendered_total {u : Overhead} (l : List (Report n m g L r)) :
    cost l + l.length*(time+portTime+Stamp.ticks) +
      tapes (paceBits r L) (l.map payload) ≤ (l.map (charges u)).sum := by
  induction l with
  | nil => simp [tapes,cost]
  | cons e l ih =>
    have hd : e.access+1 ≤ (e.access+1)*(u L+1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have ht : tapes (paceBits r L) (payload e :: l.map payload) =
        1 + Meter.renderCost (paceBits r L) (payload e) + tapes (paceBits r L) (l.map payload) := by
      cases h : payload e <;> simp [tapes,Meter.renderCost] <;> omega
    rw [ht]
    dsimp only at hd
    simp only [charges,Meter.pay,tickCost,cost,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem fees_cover (u : Overhead) :
    slots C n + (B.pacedCost p + p.length*Stamp.ticks) + slots C n ≤ (B.fees u p).sum := by
  have hb := rendered_total (u:=u) (B.log 0 p)
  have hl := Nat.mul_le_mul_right (time+portTime+Stamp.ticks) (B.one_per_row 0 p)
  have hk : slots C n ≤ slots C n * (u L+1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [fees,Meter.book,List.sum_append,List.sum_append,List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  unfold pacedCost
  rw [Nat.mul_add p.length (time+portTime) Stamp.ticks] at hl
  omega

end CoulombDynamics.Uniform.Clock.Board
