module

public import CoulombDynamics.Workspace.Borrow.Packing
public import CoulombDynamics.Frame.Schedule

/-!
# Slack for grouped interactions

Stretching each interval by 32 and using the smaller input parameter
absorbs all three choices per packed label. Size one is included.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open CoulombDynamics.Frame (chosenScale degreeBase errorBase)

variable {v u N M : ℕ} {ξ : ℝ}

def allowance (N v : ℕ) (ξ : ℝ) :=
  ((N : ℝ)⁻¹) ^ (v-1) * ξ ^ (v-2)

theorem allowance_nonneg (N v : ℕ) (hξ : 0 ≤ ξ) : 0 ≤ allowance N v ξ := by
  unfold allowance
  positivity

theorem allowance_mono (hN : 1 ≤ N) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (h : v ≤ u) :
    allowance N u ξ ≤ allowance N v ξ := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact mul_le_mul (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hn)
      (Nat.sub_le_sub_right h 1))
    (pow_le_pow_of_le_one hξ hξ' (Nat.sub_le_sub_right h 2)) (by positivity) (by positivity)

theorem allowance_two (N k : ℕ) (ξ : ℝ) :
    allowance N (k+2) ξ = (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ξ) ^ k := by
  simp only [allowance, Nat.add_sub_cancel, show k+2-1=k+1 by omega, mul_pow]
  rw [pow_succ]
  ring

theorem allowance_packed (hM : 1 ≤ M) (hle : M ≤ N) (hξ : 0 ≤ ξ)
    (hv : 1 ≤ v) :
    (1/32 : ℝ) * 3^v * allowance (2*N) v (ξ/16) ≤ allowance (4*M) v ξ := by
  rcases v with _ | (_ | k)
  · omega
  · norm_num [allowance]
  have hN := hM.trans hle
  have h₁ : ((2*N : ℕ) : ℝ)⁻¹ ≤ 2 * ((4*M : ℕ) : ℝ)⁻¹ := by
    have hle' : (M : ℝ) ≤ N := by exact_mod_cast hle
    push_cast
    field_simp
    linarith
  rw [allowance_two, allowance_two]
  have h₂ : 9/32 * ((2*N : ℕ) : ℝ)⁻¹ ≤ ((4*M : ℕ) : ℝ)⁻¹ := by
    linarith [(show 0 ≤ ((4*M : ℕ) : ℝ)⁻¹ by positivity)]
  have h₃ : 3 * (((2*N : ℕ) : ℝ)⁻¹ * (ξ/16)) ≤ ((4*M : ℕ) : ℝ)⁻¹ * ξ := by
    linarith [mul_le_mul_of_nonneg_right h₁ hξ,
      (show 0 ≤ ((4*M : ℕ) : ℝ)⁻¹ * ξ by positivity)]
  refine Eq.trans_le ?_ (mul_le_mul h₂ (pow_le_pow_left₀ (by positivity) h₃ k)
    (by positivity) (by positivity))
  rw [mul_pow (3:ℝ), pow_add]
  ring

theorem scale_for_packing (N m J q : ℕ) (hq : 15 ≤ q) :
    64 * N * degreeBase m J q ≤ chosenScale N m J q * ((1 / 256) / 16) := by
  have h : 0 ≤ degreeBase m J q := by
    have := Frame.bareScale_pos m
    unfold degreeBase
    positivity
  have hq' : (15 : ℝ) ≤ q := by exact_mod_cast hq
  unfold chosenScale errorBase
  linarith [mul_le_mul_of_nonneg_right hq' (mul_nonneg (Nat.cast_nonneg N) h)]

end CoulombDynamics.Workspace.Borrow
