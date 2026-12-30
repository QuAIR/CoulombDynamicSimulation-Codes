module

public import CoulombDynamics.Leaf.Script

/-!
# Prefix invariants of a bounded script

The state at a time index can be recovered by folding its prefix.
This description relates the relational semantics to a fixed loop
and provides bounds for every mutable word.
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
    {k : ℕ} {c : Script I J}

def applyStep (σ : I → ℤ) (x : (J → ℤ) × Polar) (u : Update I J) :=
  (u.next σ x.1,x.2.combine (u.value σ x.1))

def before (σ : I → ℤ) (c : Script I J) (r : J → ℤ) (i : ℕ) :=
  (c.take i).foldl (applyStep σ) (r,Polar.scalar 1)

@[simp] theorem before_zero :
    before σ c r 0 = (r,Polar.scalar 1) := by simp [before]

theorem before_succ {i : ℕ} (hi : i < c.length) :
    before σ c r (i+1) = applyStep σ (before σ c r i) (c.get ⟨i,hi⟩) := by
  rw [before,before,List.take_succ_eq_append_getElem hi,List.foldl_append]
  rfl

namespace Run

theorem fold (h : Run k σ c r t p) (z : Polar) :
    c.foldl (applyStep σ) (r,z) = (t,z.combine p) := by
  induction h generalizing z with
  | nil => simp
  | cons _ _ ih =>
    rw [List.foldl_cons,applyStep,ih,Polar.combine_assoc]

theorem complete (h : Run k σ c r t p) : before σ c r c.length = (t,p) := by
  rw [before,List.take_length,h.fold,Polar.one_combine]

theorem prefix_small (h : Run k σ c r t p) (i : ℕ) (z : Polar) :
    Small k ((c.take i).foldl (applyStep σ) (r,z)).1 := by
  induction h generalizing i z with
  | nil hr => simpa using hr
  | cons hr _ ih =>
    cases i with
    | zero => simpa using hr
    | succ i => exact ih i _

theorem before_small (h : Run k σ c r t p) (i : ℕ) :
    Small k (before σ c r i).1 := h.prefix_small i _

end Run
end Script
end CoulombDynamics.Leaf
