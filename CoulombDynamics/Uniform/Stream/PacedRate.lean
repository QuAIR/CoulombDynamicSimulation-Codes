module

public import CoulombDynamics.Uniform.Stream.PacedClock
public import CoulombDynamics.Uniform.Stream.ClockBillTotal
public import CoulombDynamics.Endpoints.Maker.Readout

/-!
# Worst-case delivery interval and physical correctness of the output clock
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Stream.Cursor


open Rotation Rotation.Interpreter
open CoulombDynamics.Frame (DyadicSample unitError unitError_pos)
open FinalTime (operationBits operationError)

variable {n m g C L a : ℕ} {P : Parameters} {r : Overhead}
    {B : Board n m g C L a r} {p : List (Packet C L a)}
    {l k : Run n m g (r L)} {gaps : List ℝ} {ε : ℝ}

def paceBits (r : Overhead) (L : ℕ) := operationBits (portFee r) L+1

def paceFee (r : Overhead) :=
  portFee r + portFee r*(Bank.work (Interpreter.precision (portFee r)) (charge r)+1)

namespace Board

theorem Priced.steps (h : B.Priced P gaps p) :
    ((B.log 0 p).length:ℝ) ≤ returnBound (portFee r L) n m gaps.length P gaps.sum := by
  refine le_trans ?_ h.2.2
  exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

def pacedCost (B : Board n m g C L a r) (p : List (Packet C L a)) :=
  cost (B.log 0 p) + p.length*(time + portTime) +
    tapes (paceBits r L) ((B.log 0 p).map payload)

theorem Priced.paced_total (h : B.Priced P gaps p) :
    (B.pacedCost p:ℝ) ≤ returnBound (paceFee r L) n m gaps.length P gaps.sum := by
  let t := (B.log 0 p).map payload
  let y := Bank.work (Interpreter.precision (portFee r)) (charge r) L
  have ha : ∀ z ∈ t, Allowed (charge r L) z := by
    intro z hz i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp hi
    exact pack_admitted u
  have hs : (tapes (paceBits r L) t:ℝ) ≤ (t.length:ℝ)*(y+1:ℝ) := by
    exact_mod_cast tape_bill ha (portFee r)
  have hl : t.length = (B.log 0 p).length := List.length_map _
  rw [hl] at hs
  rw [pacedCost,Nat.cast_add]
  refine (add_le_add h.2.2 (hs.trans (mul_le_mul_of_nonneg_right h.steps
    (by positivity)))).trans_eq ?_
  rw [show paceFee r L = portFee r L + portFee r L*(y+1) from rfl]
  unfold returnBound
  push_cast
  ring

theorem Agreement.paced (h : B.Agreement P (ε/2) gaps p l k)
    (hi : FinalTime.Instance P n m C gaps.sum ε)
    (hj : budgetLog n m gaps.sum ε ≤ L) (hk : gaps.length ≤ 2^L)
    (hp : p.length = gaps.length) :
    let b := paceBits r L
    let G := returnBound (portFee r L) n m gaps.length P gaps.sum
    let u := B.pacedRun hi.electrons b p gaps
    RunSpec P B.mode ε gaps G u ∧
      ∀ j, Edits (unitError b) u j → RunSpec P B.mode ε gaps G j := by
  have hG := h.2.1.steps
  have hs := FinalTime.cumulative_error hi hj
    (hG.trans (size_bounds hi hj hk (portFee r)).2)
  apply B.paced_spec hi.electrons (paceBits r L) hp h (unitError_pos _).le _ hG
  have he : unitError (paceBits r L) + unitError (paceBits r L) =
      operationError (portFee r) L := by
    rw [unitError,operationError,paceBits,pow_succ]
    field_simp
    ring
  rw [he]
  linarith [hi.accuracy]

end Board

end CoulombDynamics.Uniform.Clock
