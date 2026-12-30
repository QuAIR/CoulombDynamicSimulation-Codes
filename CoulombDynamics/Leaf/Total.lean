module

public import CoulombDynamics.Leaf.ScriptState
public import CoulombDynamics.Leaf.FactorSize

/-!
# Reading the accumulated score after a loop

An induction over the written cells recovers exactly the product
of factors emitted by the safe execution. The resulting expression
has quadratic weight in the number of steps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr
namespace Script

variable {I J : Type} {σ : I → ℤ} {r t : J → ℤ} {p : Polar}
    {k n b : ℕ} {c : Script I J}

def logged (I J : Type) (n j : ℕ) : PolarExpr (Regs I J n) :=
  if h : j < n then PolarExpr.restore (fun a => .inr (⟨j,h⟩,a)) else PolarExpr.scalar 1

def total (I J : Type) (n : ℕ) := PolarExpr.history (logged I J n) n

theorem logged_width (I J : Type) (n j : ℕ) : (logged I J n j).width ≤ 18 := by
  unfold logged
  split
  · exact (PolarExpr.restore_width _).le
  · change 6 ≤ 18
    decide

theorem total_width (I J : Type) (n : ℕ) :
    (total I J n).width ≤ 192*(n+1)^2 :=
  PolarExpr.history_width _ (logged_width I J n) n

theorem logged_read {i : ℕ} (hi : i < c.length) :
    (logged I J c.length i).read (state σ c r c.length) =
      (c.get ⟨i,hi⟩).value σ (before σ c r i).1 := by
  rw [logged,dite_eq_left hi]
  change _ = (c.get ⟨i,hi⟩).factor.read (base σ c r i)
  apply PolarExpr.restore_store
  intro a
  simp [state]

theorem history_read {i : ℕ} (hi : i ≤ c.length) :
    (PolarExpr.history (logged I J c.length) i).read (state σ c r c.length) =
      (before σ c r i).2 := by
  induction i with
  | zero => simp [PolarExpr.history]
  | succ i ih =>
    rw [PolarExpr.history,PolarExpr.read_combine,ih (le_of_lt hi),logged_read hi,
      before_succ hi]
    rfl

theorem Run.total_read (h : Run k σ c r t p) :
    (total I J c.length).read (state σ c r c.length) = p := by
  rw [total,history_read le_rfl,h.complete]

theorem Run.state_read (h : Run k σ c r t p) (i : I ⊕ J) :
    state σ c r c.length (.inl i) = Sum.elim σ t i := by
  simp [state,base,h.complete]

end Script
end CoulombDynamics.Leaf
