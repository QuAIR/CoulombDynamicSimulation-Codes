module

public import CoulombDynamics.Partition.Allocate

/-!
# Register actions are independent of the choice of decidable equality
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Procedure

open Execution

variable {D α : Type} {p : Procedure D} {i j : DecidableEq D}
  {e d : α ↪ Bits D} {v a : ℕ} {A : Matrix α α ℂ} {r : ℝ}

theorem Fits.changeEq (h : @Fits D i p v a) : @Fits D j p v a := by
  cases Subsingleton.elim i j
  exact h

variable [Fintype D]

theorem Idle.changeEq (h : @Idle D _ i p) : @Idle D _ j p := by
  cases Subsingleton.elim i j
  exact h

theorem MovesOn.changeEq (h : @MovesOn D α _ i p e d) : @MovesOn D α _ j p e d := by
  cases Subsingleton.elim i j
  exact h

variable [Fintype α] [DecidableEq α]

theorem Acts.changeEq (h : @Acts D α _ i _ _ p e A r) : @Acts D α _ j _ _ p e A r := by
  cases Subsingleton.elim i j
  exact h

end CoulombDynamics.Partition.Procedure
