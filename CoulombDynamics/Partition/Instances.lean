module

public import CoulombDynamics.Partition.Staging

/-!
# Independence from equality-decision procedures

Large nested workspaces can have more than one definitionally distinct
equality test. Renaming an equality instance never changes a gate list,
its evaluation, its schedule, or the clean error on any subspace.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Instances

open Execution
open scoped Matrix.Norms.L2Operator

variable {W α : Type} {i j : DecidableEq W} {p : Program W} {a : ℕ}

theorem runs (h : @RunsIn W i p a) : @RunsIn W j p a := by
  cases Subsingleton.elim i j
  exact h

variable [Fintype W] {x y : Bits W}

theorem sends (h : @Sends W _ i p x y) : @Sends W _ j p x y := by
  cases Subsingleton.elim i j
  exact h

theorem eval (p : Program W) : @Program.eval W _ i p = @Program.eval W _ j p := by
  cases Subsingleton.elim i j
  rfl

variable [Fintype α] [DecidableEq α] {e : α ↪ Bits W} {A : Matrix α α ℂ} {ε : ℝ}

theorem error (h : letI : DecidableEq W := i
                   ‖Program.eval p * encode e - encode e * A‖ ≤ ε) :
    letI : DecidableEq W := j
    ‖Program.eval p * encode e - encode e * A‖ ≤ ε := by
  cases Subsingleton.elim i j
  exact h

end CoulombDynamics.Partition.Instances
