module

public import CoulombDynamics.Workspace.Logic
public import CoulombDynamics.Workspace.Sampling.Rank

/-!
# Testing the unary prefix of a Dyson sample
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Sampling

open Execution Leaf Network

variable {I : Type} [Fintype I] [DecidableEq I]

def active : {n : ℕ} → (Fin n → I) → Fin n → Network I Unit
  | 0, _, i => Fin.elim0 i
  | _+1, f, i => Fin.cases (bit (f 0))
      (fun j => (bit (f 0)).times (active (f ∘ Fin.succ) j)) i

theorem run_active {n : ℕ} (f : Fin n → I) (i : Fin n) (x : Bits I) :
    (active f i).run x () = if i.val < Grid.order n (x ∘ f) then 1 else 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have he : x (f 0) = 0 ∨ x (f 0) = 1 := by generalize x (f 0) = v; fin_cases v <;> decide
    cases i using Fin.cases with
    | zero =>
      rcases he with h|h <;> simp [active, Grid.order, h]
    | succ i =>
      rw [active, Fin.cases_succ, run_times, run_bit, ih, Grid.order]
      rcases he with h|h <;> simp [h, Function.comp_def]

theorem size_active {n : ℕ} (f : Fin n → I) (i : Fin n) :
    (active f i).size ≤ 8*n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [active]; omega
    | succ i =>
      rw [active, Fin.cases_succ, size_times, size_bit]
      have := ih (f ∘ Fin.succ) i
      omega

end CoulombDynamics.Workspace.Sampling
