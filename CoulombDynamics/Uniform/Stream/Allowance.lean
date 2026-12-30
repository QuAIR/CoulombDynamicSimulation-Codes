module

public import CoulombDynamics.Uniform.Stream.InputSlots
public import CoulombDynamics.Endpoints.GateBits
public import CoulombDynamics.Returns.Robust

/-!
# Paying for the input and final scans at both endpoints
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Preparation

open Execution Model Rotation Workspace.Borrow.Listing.InPlace

open FinalTime

variable {n m C K L : ℕ} {p : Parameters} {T ε : ℝ}

/-- This addition depends only on the source constant. It does not
depend on the number or placement of the requests. -/
def reserve (C : ℕ) (r : Overhead) : Overhead :=
  r + Overhead.const (2*directoryFactor C)

theorem reserve_bound (C n : ℕ) (a : ℕ) {d : ℝ} (h : 1 ≤ d) :
    (slots C n:ℝ) + a*n*d + slots C n ≤ ((a + 2*directoryFactor C:ℕ):ℝ)*n*d := by
  have hu : (2:ℝ)*directoryFactor C*n ≤ 2*directoryFactor C*n*d :=
    le_mul_of_one_le_right (by positivity) h
  unfold slots
  push_cast
  linarith

theorem final_bound (C : ℕ) (r : Overhead) (v : Mode) (hn : 1 ≤ n) (ht : 0 ≤ T) :
    (slots C n:ℝ) + v.scans n * gateBound (r L) n m p T + slots C n ≤
      v.scans n * gateBound (reserve C r L) n m p T := by
  have hv : (1:ℝ) ≤ v.scans n := by exact_mod_cast (v.scans_bounds hn).1
  have hb := budget_ge n m p ht
  have hh := reserve_bound C n (r L) (one_le_mul_of_one_le_of_one_le hv hb)
  change _ ≤ (v.scans n:ℝ)*gateBound (r L+2*directoryFactor C) n m p T
  unfold gateBound
  unfold budget at hh
  linarith

theorem returns_bound (C n : ℕ) (r : Overhead) (hK : 1 ≤ K) (ht : 0 ≤ T) :
    (slots C n:ℝ) + returnBound (r L) n m K p T + slots C n ≤
      returnBound (reserve C r L) n m K p T := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  exact reserve_bound C n (r L)
    (hk.trans (le_add_of_nonneg_right (mul_nonneg ht (rate_nonneg _ _ _))))

theorem half_bounds (hi : Instance p n m C T ε) :
    Instance p n m C T (ε/2) ∧ budgetLog n m T ε ≤ budgetLog n m T (ε/2) ∧
    budgetLog n m T (ε/2) ≤ budgetLog n m T ε+1 := by
  have ha := hi.accuracy
  refine ⟨⟨hi.admissible,hi.electrons,hi.cutoff,hi.time,by linarith,by linarith [hi.tol]⟩,
    Returns.log_mono _ _ hi.time le_rfl (by positivity) (by linarith),?_⟩
  have h := Returns.outputLog_half n m 1 T ε
  unfold Returns.outputLog at h
  omega

end CoulombDynamics.Uniform.Preparation
