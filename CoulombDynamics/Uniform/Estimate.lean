module

public import CoulombDynamics.Uniform.Words
public import CoulombDynamics.Model.Precision

/-!
# Reading an error tolerance without an exact real comparison
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

variable {b L n m : ℕ} {T ε : ℝ}

def accepts (z : ℤ) : Bool := decide (5 ≤ z)

theorem accepts_small (s : DyadicSample b ε) (h : accepts s.code = true) :
    ε/2 ≤ s.down ∧ s.down ≤ ε := by
  have hp := unitError_pos b
  have hs : 5 ≤ s.code := of_decide_eq_true h
  have he : 5 * unitError b ≤ gridValue b s.code := by
    rw [gridValue,unitError,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  have hh := (abs_le.mp s.close).1
  have hh' := s.error
  exact ⟨by linarith,s.le (by linarith)⟩

theorem accepts_large (s : DyadicSample b ε) (h : 6 * unitError b ≤ ε) :
    accepts s.code = true := by
  have hs : 5 * unitError b ≤ gridValue b s.code := by linarith [(abs_le.mp s.close).2]
  rw [gridValue,unitError,← mul_div_assoc,mul_one] at hs
  have hi : (5:ℝ) ≤ s.code := (div_le_div_iff_of_pos_right (by positivity)).mp hs
  simp only [accepts,decide_eq_true_eq]
  exact_mod_cast hi

theorem tolerance_finishes (s : DyadicSample (L+3) ε) (he : 0 < ε)
    (h : 1/ε ≤ 2^L) : accepts s.code = true := by
  apply accepts_large
  rw [unitError,pow_add,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh := (div_le_iff₀ he).mp h
  linarith

def upward (s : DyadicSample 0 T) := gridValue 0 s.code + 1

theorem upward_bound (s : DyadicSample 0 T) : T ≤ upward s ∧ upward s ≤ T + 2 := by
  have h := abs_le.mp s.close
  rw [unitError,pow_zero,div_one] at h
  unfold upward
  constructor <;> linarith

theorem approximated_size {t e : ℝ} (ht : 0 ≤ T) (he : 0 < ε)
    (ht' : T ≤ t ∧ t ≤ T + 2) (he' : ε/2 ≤ e ∧ e ≤ ε) :
    logSize n m T ε ≤ logSize n m t e ∧ logSize n m t e ≤ 8 * logSize n m T ε := by
  have h₁ : 0 < e := by linarith
  have h₂ : 0 ≤ t := ht.trans ht'.1
  unfold logSize
  have hn : 0 ≤ (n:ℝ)*modes m := by positivity
  constructor
  · gcongr <;> linarith
  have ha : 1 + t ≤ 4 * (1+T) := by linarith
  have hb : (n:ℝ)*modes m*(1+t)/e ≤ (n:ℝ)*modes m*(4*(1+T))/(ε/2) := by
    gcongr; linarith
  have hc : (n:ℝ)*modes m*(4*(1+T))/(ε/2) = 8*((n:ℝ)*modes m*(1+T)/ε) := by ring
  linarith

theorem estimated_budget {t e : ℝ} (ht : 0 ≤ T) (he : 0 < ε)
    (ht' : T ≤ t ∧ t ≤ T + 2) (he' : ε/2 ≤ e ∧ e ≤ ε) :
    budgetLog n m T ε ≤ budgetLog n m t e ∧ budgetLog n m t e ≤ budgetLog n m T ε + 3 := by
  have hh := approximated_size (n:=n) (m:=m) ht he ht' he'
  refine ⟨budgetLog_le.mpr ⟨budgetLog_min _ _ _ _,hh.1.trans (logSize_bound _ _ _ _)⟩,
    budgetLog_le.mpr ⟨by have := budgetLog_min n m T ε; omega,?_⟩⟩
  rw [pow_add]
  linarith [hh.2,logSize_bound n m T ε]

end CoulombDynamics.Uniform
