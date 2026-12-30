module

public import CoulombDynamics.Uniform.Stream.ClockTagged

/-!
# Dimensions for the return clock at any sufficient precision
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Stream.Cursor

open Workspace.Free (axisCost axisCost_le)

/-- A single read length accommodates the count, the total time,
the phase prefix accumulator and all fields of a gate address. -/
theorem room_at {n m C K L : ℕ} {T ε : ℝ} {P : Parameters}
    (r : Overhead) (hi : FinalTime.Instance P n m C T ε)
    (hL : outputLog n m T (ε/2/2) K ≤ L) :
    budgetLog n m T ε ≤ L ∧ Nat.clog 2 K ≤ L ∧ T ≤ (2:ℝ)^L ∧
      4*axisCost m+(4*L+25) ≤ charge r L := by
  have he := hi.accuracy
  have hl : budgetLog n m T ε ≤ L := (log_mono n m hi.time le_rfl
    (by positivity) (by linarith : ε/2/2 ≤ ε)).trans (by unfold outputLog at hL; omega)
  refine ⟨hl,by unfold outputLog at hL; omega,?_,?_⟩
  · exact (by linarith : T ≤ 1+T).trans
      (hi.scale.2.2.1.trans (pow_le_pow_right₀ (by norm_num) hl))
  have := axisCost_le hi.electrons hi.cutoff hi.time he hi.le_one hl
  rw [charge_eq,overhead_apply]
  omega

end CoulombDynamics.Uniform.Clock
