module

public import CoulombDynamics.Frame.Sample

/-!
# Obtaining an accuracy answer for a single output segment
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Frame.DyadicSample

open Model

variable {b d K : ℕ} {x : ℝ}

/-- The Euclidean remainder is at most d-1. The extra unit exactly
accounts for one grid step of input uncertainty. -/
def divideBy (a : DyadicSample b x) (hd : 0 < d) : DyadicSample b (x/d) where
  code := a.code / d
  close := by
    have hp : 0 < (2:ℝ)^b := by positivity
    have hd' : 0 < (d:ℝ) := by positivity
    have hi : |x*(2:ℝ)^b - a.code| ≤ 1 := by
      have h := a.close
      rw [unitError,le_div_iff₀ hp,← abs_of_pos hp,← abs_mul] at h
      rw [gridValue,sub_mul,div_mul_cancel₀ _ hp.ne'] at h
      exact h
    let r := a.code % (d:ℤ)
    have h₁ : (0:ℝ) ≤ r := by
      exact_mod_cast (Int.emod_nonneg a.code (by positivity : (d:ℤ) ≠ 0))
    have h₂ : (r:ℝ)+1 ≤ d := by
      have : r+1 ≤ (d:ℤ) := Int.emod_lt_of_pos _ (by positivity)
      exact_mod_cast this
    have h₃ : ((a.code / (d:ℤ) : ℤ) : ℝ)*d + r = a.code := by
      have hh := Int.emod_add_mul_ediv a.code (d:ℤ)
      rw [add_comm,mul_comm] at hh
      exact_mod_cast hh
    have hx : |x*(2:ℝ)^b - ((a.code / (d:ℤ) : ℤ) : ℝ)*d| ≤ d := by
      rw [abs_le] at hi ⊢
      constructor <;> linarith
    rw [gridValue,unitError,le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp,
      sub_mul,div_mul_cancel₀ _ hp.ne',div_mul_eq_mul_div,div_sub' hd'.ne',
      abs_div,abs_of_pos hd',div_le_one hd']
    simpa only [mul_comm (d:ℝ)] using hx

def perOutput (a : DyadicSample b x) (h : 1 ≤ K) : DyadicSample b (x/2/K/3) := by
  simpa only [Nat.cast_ofNat] using ((a.divideBy (d:=2) (by decide)).divideBy h).divideBy (d:=3) (by decide)

end CoulombDynamics.Frame.DyadicSample
