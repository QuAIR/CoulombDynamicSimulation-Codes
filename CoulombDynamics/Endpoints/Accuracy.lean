module

public import CoulombDynamics.Endpoints.Tuning

/-!
# Controlling the total simulation error

Polynomial factors and powers of the number of records are accounted
for before choosing the common precision constant.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Real

def segmentError (u : Overhead) (Q N : ℕ) : ℝ :=
  (u Q : ℝ) * (N:ℝ)^8 * exp (-(Q:ℝ)/4)

theorem segmentError_nonneg (u : Overhead) (Q N : ℕ) :
    0 ≤ segmentError u Q N := by unfold segmentError; positivity

theorem two_pow_le_exp (k : ℕ) : (2:ℝ)^k ≤ exp k := by
  have h : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa only [← Real.exp_natCast_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h k

theorem dyadic_le_decay (Q : ℕ) : (1:ℝ)/2^Q ≤ exp (-(Q:ℝ)/4) := by
  rw [one_div,neg_div,exp_neg]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  have he : exp ((1:ℝ)/4) ≤ 2 := by
    have hh : exp ((1:ℝ)/4)^4 ≤ (2:ℝ)^4 := by
      rw [← Real.exp_natCast_mul]
      norm_num
      linarith [Real.exp_one_lt_three]
    exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num) hh
  simpa only [← Real.exp_natCast_mul,mul_one_div] using pow_le_pow_left₀ (exp_pos _).le he Q

variable {C a L Q N : ℕ} {ε : ℝ}

theorem Tuned.allowance_error (h : Tuned C a L Q) (he : 0 < ε)
    (he' : 1 / ε ≤ 2^L) :
    exp (Q/8 + (4*(L:ℝ) + 8*sizeBits C L) + -(Q:ℝ)/4) ≤ ε/16 := by
  have hs := h.low
  have hr : 256*((a:ℝ)+128+sizeBits C L+L) ≤ Q := by exact_mod_cast hs
  have he'' : exp (-(L:ℝ)) ≤ ε := by
    rw [exp_neg, ← one_div]
    exact (div_le_iff₀ (exp_pos _)).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ he).mp (he'.trans (two_pow_le_exp _)))
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<16)]
  have h₁₆ : (16:ℝ) ≤ exp 4 := by convert two_pow_le_exp 4 using 1; norm_num
  apply (mul_le_mul_of_nonneg_left h₁₆ (exp_pos _).le).trans
  rw [← exp_add]
  refine (exp_le_exp.mpr ?_).trans he''
  linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) (sizeBits C L),
    Nat.cast_nonneg (α:=ℝ) L]

theorem Tuned.total_error (h : Tuned C a L Q) (u r : Overhead)
    (hp : ((r*u) Q:ℝ) ≤ exp (Q/8)) (hN : N ≤ 2^sizeBits C L)
    (he : 0 < ε) (he' : 1/ε ≤ 2^L) {R : ℕ} (hR : (R:ℝ) ≤ r Q * (2:ℝ)^(4*L)) :
    R * segmentError u Q N ≤ ε / 16 := by
  have h₁ : (2:ℝ)^(4*L) ≤ exp (4*(L:ℝ)) := by simpa using two_pow_le_exp (4*L)
  have h₂ : (N:ℝ)^8 ≤ exp (8*(sizeBits C L:ℝ)) := by
    have hn : (N:ℝ) ≤ exp (sizeBits C L) :=
      (show (N:ℝ) ≤ 2^sizeBits C L by exact_mod_cast hN).trans (two_pow_le_exp _)
    simpa only [← Real.exp_natCast_mul,Nat.cast_ofNat] using pow_le_pow_left₀ (by positivity) hn 8
  calc
    _ ≤ (r Q * (2:ℝ)^(4*L)) * segmentError u Q N :=
      mul_le_mul_of_nonneg_right hR (segmentError_nonneg _ _ _)
    _ = ((r*u) Q:ℝ) * ((2:ℝ)^(4*L)*(N:ℝ)^8) * exp (-(Q:ℝ)/4) := by
      unfold segmentError
      rw [Overhead.times_eval,Nat.cast_mul]
      ring
    _ ≤ exp (Q/8) * (exp (4*(L:ℝ))*exp (8*(sizeBits C L:ℝ))) * exp (-(Q:ℝ)/4) := by
      gcongr
    _ ≤ ε / 16 := by
      rw [← exp_add,← exp_add,← exp_add]
      exact h.allowance_error he he'

end CoulombDynamics.FinalTime
