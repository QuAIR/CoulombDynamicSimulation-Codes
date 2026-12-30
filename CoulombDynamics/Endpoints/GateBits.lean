module

public import CoulombDynamics.Execution.SizeBits
public import CoulombDynamics.Execution.Approximation
public import CoulombDynamics.Endpoints.Instance

/-!
# A common precision for all gates and all cuts
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

variable {r : Overhead} {n m g C K L d : ℕ} {T ε : ℝ} {p : Parameters}

/-- Counts both a scan of the full input and the possibility of many cuts.
Using both factors here loses no more than a constant in the bit bound. -/
def gateExponent (r : Overhead) (L : ℕ) := (r.slope+6)*L

def operationBits (r : Overhead) (L : ℕ) := gateExponent r L + L + 2

def operationError (r : Overhead) (L : ℕ) : ℝ := 1 / 2^operationBits r L

theorem operationBits_eq (r : Overhead) (L : ℕ) :
    operationBits r L = (r.slope + 7) * L + 2 := by
  unfold operationBits gateExponent
  ring

theorem return_exponent (h : Instance p n m C T ε) (r : Overhead)
    (hj : budgetLog n m T ε ≤ L) (hk : (K:ℝ) ≤ 2^L) :
    (n:ℝ) * returnBound (r L) n m K p T ≤ 2^gateExponent r L := by
  have hL : 1 ≤ L := le_trans (by have := budgetLog_min n m T ε; omega) hj
  have h₂ : (2:ℝ)^budgetLog n m T ε ≤ 2^L := pow_le_pow_right₀ (by norm_num) hj
  have hn := h.scale.1.trans h₂
  have hu := budget_binary p m hn h.time (h.scale.2.2.1.trans h₂)
  have hr : 0 ≤ T * rate n m p := mul_nonneg h.time (rate_nonneg _ _ _)
  have hv : (K:ℝ)+T*rate n m p ≤ 2^L*budget n m p T := by
    rw [budget,mul_add,mul_one]
    exact add_le_add hk (le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num)))
  have he := r.bits_real L hL
  unfold returnBound
  calc
    _ ≤ (2:ℝ)^L * (2^(r.slope*L) * 2^L * (2^L*2^(3*L))) := by
      have htail := hv.trans (mul_le_mul_of_nonneg_left hu (by positivity))
      have : 0 ≤ (K:ℝ) + T * rate n m p := by positivity
      gcongr
    _ = _ := by
      simp only [← pow_add]
      congr 1
      unfold gateExponent
      ring

theorem gate_exponent (h : Instance p n m C T ε) (r : Overhead)
    (hj : budgetLog n m T ε ≤ L) (v : Mode) :
    (v.scans n:ℝ) * gateBound (r L) n m p T ≤ 2^gateExponent r L := by
  have h₁ : ((1:ℕ):ℝ) ≤ 2^L := by simpa using one_le_pow₀ (n:=L) (show (1:ℝ) ≤ 2 by norm_num)
  have hu := return_exponent h r hj h₁
  rw [returnBound,Nat.cast_one] at hu
  refine le_trans ?_ hu
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (v.scans_bounds h.electrons).2)
    (mul_nonneg (by positivity) (budget_ge n m p h.time |>.trans' zero_le_one))

theorem cumulative_error (h : Instance p n m C T ε)
    (hj : budgetLog n m T ε ≤ L) (hd : (d:ℝ) ≤ 2^gateExponent r L) :
    d * operationError r L ≤ ε/4 := by
  have hx : 1 / ε ≤ 2^L := h.scale.2.2.2.trans (pow_le_pow_right₀ (by norm_num) hj)
  have he := (div_le_iff₀ h.accuracy).mp hx
  rw [operationError,operationBits,pow_add,pow_add,← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ ≤ (2:ℝ)^gateExponent r L * (2^L * ε) * 4 := by
      gcongr
      exact hd.trans (le_mul_of_one_le_right (by positivity) he)
    _ = _ := by ring

end CoulombDynamics.FinalTime
