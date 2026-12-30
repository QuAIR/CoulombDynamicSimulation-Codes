module

public import CoulombDynamics.Partition.Driver

/-!
# Operator semantics on every valid layout, including terminal and empty banks
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution ColorWord Schedule Dispatch.Costs CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 640000

variable {n N Q P S w H m g d warm W : ℕ} {leaf : Overhead} {J σ V : Type}

variable {D : System n m g N w σ V} {ξ T ε r s : ℝ}

/-- Correctness is uniform over all finite layouts, including the layouts
selected by coherent control words in the parent call. -/
def Solves (D : System n m g N w σ V) (Q P W : ℕ) (ξ T : ℝ)
    (p : Procedure (Array S w m g)) (ε : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (A : Layout N S J V), A.Valid D Q P W ξ T →
    p.Acts (A.embedding D) (A.target D T) ε

theorem empty_target [Fintype J] (A : Layout N S J V) (ha : A.Valid D Q P 0 ξ T) :
    A.target D T = 1 := by
  let _ : IsEmpty J := ⟨fun j => (not_lt_of_ge (ha.size j)) (A.cells.positive j)⟩
  ext x y
  have he : x = y := funext fun j => isEmptyElim j
  rw [Layout.target,Matrix.of_apply,he,Matrix.one_apply_eq]
  simp

theorem terminal_meaning (h : Geometry Q N d warm S W)
    (ht : Schedule.build Q d warm S = .terminal S) (hε : 0 ≤ ε) :
    Solves D Q P W ξ T (S := S) (Procedure.nil _) ε := by
  have hw := h.terminal ht
  subst W
  intro J _ A ha
  rw [empty_target A ha]
  exact Procedure.nil_acts _ hε

theorem Solves.child [NeZero Q] [Fintype J] {R : ℕ} {A : Layout N S J V}
    {p : Procedure (Array R w m g)}
    (hp : Solves D Q P (W/(32*Q)) ξ T p ε)
    (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ) (ha : A.Valid D Q P W ξ T) :
    Dispatch.ChildActs hQ hξ ha p ε := by
  intro z
  let F := A.splitAt z D hQ R
  exact Dispatch.acts_cast (hp (F.child hQ hξ ha) (F.child_valid hQ hξ ha))

def error (N Q : ℕ) (A : Schedule) : ℝ := A.visits * localBound N Q 1

theorem error_nonneg (N Q : ℕ) (A : Schedule) : 0 ≤ error N Q A := by
  unfold error localBound
  positivity

theorem error_step (hs : S ≤ 2*N) (F I : Schedule) :
    S * Real.exp (-(Q : ℝ)/4) +
      (2*error N Q F + error N Q I + 10*N*Real.exp (-(Q:ℝ)/4)) ≤
    error N Q (.split S F I) := by
  have h : (S:ℝ) ≤ 2*N := by exact_mod_cast hs
  have he := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(Q : ℝ)/4)).le
  have e : localBound N Q 1 = 10*N*Real.exp (-(Q:ℝ)/4) +
      2*N*((((1:ℕ):ℝ))*Real.exp (-(Q:ℝ)/4)) := rfl
  unfold error
  rw [e,Schedule.visits]
  push_cast
  linarith

end CoulombDynamics.Partition.Window.Driver
