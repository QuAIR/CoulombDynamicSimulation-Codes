module

public import CoulombDynamics.Endpoints.Instance

/-!
# Discharging all size-dependent choices in a single fixed polynomial
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Overhead Workspace

def axisRate : Overhead := (input+2)^2+(input+2)+4

def finalRate (C a : ℕ) (f u : Overhead) : Overhead :=
  u.subst (allowance C a) + 3*(stageRate C f u).subst (allowance C a) + 3*axisRate

theorem finalRate_eq (C a : ℕ) (f u : Overhead) (L : ℕ) :
    finalRate C a f u L =
      u (allowance C a L) + 3*stageRate C f u (allowance C a L) + 3*axisRate L := by
  rw [finalRate,plus_eval,plus_eval,times_eval,times_eval,subst_apply,subst_apply]
  rfl

variable {n m L C a Q : ℕ} {p : Parameters} {T ε : ℝ}

theorem Tuned.final_rate_le (h : Tuned C a L Q) (f u : Overhead) :
    u Q + 3*stageRate C f u Q + 3*axisRate L ≤ finalRate C a f u L := by
  rw [finalRate_eq]
  have hu := u.monotone h.high
  have hr := (stageRate C f u).monotone h.high
  omega

theorem Mode.levels_le (v : Mode) (C n : ℕ) (hL : 1 ≤ L) (hq : L ≤ Q) :
    v.levels C n Q ≤ v.levels C n L := by
  unfold levels
  split
  · apply Nat.pow_le_pow_right (by decide)
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.log_anti_left (by omega) (by omega)))
  · exact le_rfl

theorem Mode.multiplier (v : Mode) (hn : 1 ≤ n) (ht : 0 ≤ T) (m : ℕ) (p : Parameters) :
    1 ≤ v.scans n * budget n m p T :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast (v.scans_bounds hn).1) (budget_ge _ _ _ ht)

theorem Mode.total_rate (v : Mode) (f u : Overhead) (ht : Tuned C a L Q)
    (hn : 1 ≤ n) (hT : 0 ≤ T) (ha : Free.axisCost m ≤ axisRate L) (l : ℕ) :
    3*v.total (stageRate C f u Q) n m p T l + 3*(Free.axisCost m:ℝ)*l ≤
      v.total (finalRate C a f u L) n m p T l := by
  have hh := v.multiplier hn hT m p
  have ha' : 3*(Free.axisCost m:ℝ) ≤ 3*(axisRate L:ℝ)*(v.scans n * budget n m p T) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hh)
  have hr : 3*(stageRate C f u Q:ℝ) + 3*axisRate L ≤ finalRate C a f u L :=
    by exact_mod_cast (show 3*stageRate C f u Q+3*axisRate L ≤ finalRate C a f u L by
      have := ht.final_rate_le f u; omega)
  have h' := mul_le_mul_of_nonneg_right hr (zero_le_one.trans hh)
  unfold total
  rw [mul_assoc (finalRate C a f u L:ℝ),mul_assoc (stageRate C f u Q:ℝ)]
  linear_combination (l:ℝ) * ha' + (l:ℝ) * h'

theorem Mode.total_mono (v : Mode) (hT : 0 ≤ T) (y : ℕ) {l l' : ℕ} (hl : l ≤ l') :
    v.total y n m p T l ≤ v.total y n m p T l' := by
  have hh := zero_le_one.trans (budget_ge n m p hT)
  unfold total
  gcongr

end CoulombDynamics.FinalTime
