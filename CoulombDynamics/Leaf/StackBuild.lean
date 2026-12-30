module

public import CoulombDynamics.Leaf.ParseTape
public import CoulombDynamics.Leaf.Build

/-!
# Replay a tape into the actual reversible network

A stack item is a concrete network, including its work wires and
pulse labels. The replay accounts for copying both the old and new
stack at every instruction, even if the implementation shares them.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Expr

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Workspace.Network

variable {I D : Type} [Fintype D] [DecidableEq D] {w t k : ℕ}
    (v : I → Network D (Arithmetic.Z w))

abbrev Stack (D : Type) [Fintype D] [DecidableEq D] (w : ℕ) :=
  List (Network D (Arithmetic.Z w))

def buildStep (s : Stack D w) (a : Token I) : Stack D w :=
  match a, s with
  | .input i, _ => v i :: s
  | .literal z, _ => constant D (signedDigits w z) :: s
  | .negative, x::r => x.thenNet (signedNeg w) :: r
  | .root, x::r => x.thenNet (Arithmetic.root w) :: r
  | .plus, y::x::r => (x.fork y).thenNet (signedAdd w) :: r
  | .times, y::x::r => (x.fork y).thenNet (signedMul w) :: r
  | .quotient, y::x::r => (x.fork y).thenNet (Arithmetic.quotient w) :: r
  | .select, z::u::y::x::r => ((x.fork y).fork (u.fork z)).thenNet (Arithmetic.branch w) :: r
  | _, _ => s

set_option maxHeartbeats 800000 in
theorem build_step (s : List (Expr I)) (a : Token I) :
    buildStep v (s.map (build v)) a = (parseStep s a).map (build v) := by
  rcases s with _|⟨x, _|⟨y, _|⟨u, _|⟨z,t⟩⟩⟩⟩ <;> cases a <;> rfl

theorem build_fold (c : List (Token I)) (s : List (Expr I)) :
    c.foldl (buildStep v) (s.map (build v)) = (c.foldl parseStep s).map (build v) := by
  induction c generalizing s with
  | nil => rfl
  | cons a c ih => rw [List.foldl_cons,build_step,ih,List.foldl_cons]

theorem rebuild (e : Expr I) : e.tape.foldl (buildStep v) [] = [build v e] := by
  have h := build_fold v e.tape []
  rw [parse_tape] at h
  exact h

def live (s : Stack D w) := (s.map (fun x => x.size+1)).sum

theorem live_map (ht : ∀ i, (v i).size ≤ t) (s : List (Expr I)) :
    live (s.map (build v)) ≤ stackWeight s * (nodeCost w t + 1) := by
  induction s with
  | nil => simp [live,stackWeight]
  | cons e s ih =>
    simp only [live,stackWeight,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
    apply Nat.add_le_add _ ih
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (build_size v ht e) e.weight_pos

def partialStack (c : List (Token I)) (j : ℕ) : Stack D w :=
  (c.take j).foldl (buildStep v) []

theorem live_prefix (ht : ∀ i, (v i).size ≤ t) {c : List (Token I)}
    (hc : price c ≤ k) (j : ℕ) : live (partialStack v c j) ≤ k * (nodeCost w t + 1) := by
  have eq := build_fold v (c.take j) []
  rw [List.map_nil] at eq
  rw [partialStack,eq]
  exact (live_map v ht _).trans
    (Nat.mul_le_mul_right _ ((stack_peak c j).trans hc))

def work (c : List (Token I)) :=
  ∑ i : Fin c.length, (1 + live (partialStack v c i.val) + live (partialStack v c (i.val+1)))

def workBound (w t k : ℕ) := k * (1+2*(k*(nodeCost w t+1)))

theorem work_le (ht : ∀ i, (v i).size ≤ t) {c : List (Token I)} (hc : price c ≤ k) :
    work v c ≤ workBound w t k := by
  let b := k * (nodeCost w t + 1)
  have he (i : ℕ) : live (partialStack v c i) ≤ b := live_prefix v ht hc i
  apply le_trans (b:=∑ _i : Fin c.length, (1 + 2*b))
  · exact Finset.sum_le_sum fun i _ => by
      have := he i.val
      have := he (i.val+1)
      omega
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((length_le_price _).trans hc)

namespace TapeCode

variable [Fintype I] [Address I]

def replay (c : TapeCode (Fintype.card I) k) : Network D (Arithmetic.Z w) :=
  ((unpack I c).foldl (buildStep v) []).headD (constant D 0)

@[simp] theorem replay_pack (e : Expr I) (he : e.weight ≤ k) :
    replay v (pack e he) = build v e := by
  rw [replay,unpack_pack,rebuild]
  rfl

theorem bounds (ht : ∀ i, (v i).size ≤ t) (c : TapeCode (Fintype.card I) k) :
    work v (unpack I c) ≤ workBound w t k ∧
    ∀ j, live (partialStack v (unpack I c) j) ≤ k*(nodeCost w t+1) := by
  have hc : price (unpack I c) ≤ k := by rw [unpack,price_map]; exact c.budget
  exact ⟨work_le v ht hc,live_prefix v ht hc⟩

end TapeCode
end CoulombDynamics.Leaf.Expr
