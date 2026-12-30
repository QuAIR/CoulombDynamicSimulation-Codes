module

public import CoulombDynamics.Uniform.Calibrate

/-!
# Selecting a safe resolution from finite samples
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

variable {L n m b : ℕ} {T ε : ℝ}

theorem safe_scale (a : DyadicSample 0 T) (s : DyadicSample b ε)
    (ht : 0 ≤ T) (he : 0 < ε) (h : accepts s.code = true) :
    budgetLog n m T ε ≤ calibration n m b a.code s.code ∧
    calibration n m b a.code s.code ≤ budgetLog n m T ε + 3 := by
  rw [calibration_exact n m a s ht h]
  exact estimated_budget ht he (upward_bound a) (accepts_small s h)

/-- This auxiliary tolerance is used only to transport correctness.
The gate generator never evaluates it. -/
def stricterValue (n m : ℕ) (T : ℝ) (L : ℕ) : ℝ :=
  n*modes m*(1+T)/((2:ℝ)^L-4)

theorem stricterValue_spec (hn : 1 ≤ n) (ht : 0 ≤ T) (he : 0 < ε) (h : budgetLog n m T ε ≤ L) :
    let δ := stricterValue n m T L; 0 < δ ∧ δ ≤ ε ∧ budgetLog n m T δ = L := by
  let a := (n:ℝ)*modes m*(1+T)
  have ha : 0 < a := by unfold a modes; positivity
  obtain ⟨h₄,hsize⟩ := budgetLog_le.mp h
  have hd : 0 < (2:ℝ)^L-4 := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h₄
    linarith
  let e := a / ((2:ℝ)^L-4)
  have he' : logSize n m T e = 2^L := by
    change 4+a/(a/((2:ℝ)^L-4)) = 2^L
    rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ ha.ne']
    ring
  change 0 < e ∧ e ≤ ε ∧ budgetLog n m T e = L
  refine ⟨by unfold e; positivity,?_,?_⟩
  · rw [logSize] at hsize
    have hh : a / ε ≤ 2^L-4 := by unfold a; linarith
    exact (div_le_iff₀ hd).mpr (by rw [mul_comm]; exact (div_le_iff₀ he).mp hh)
  apply le_antisymm (budgetLog_le.mpr ⟨h₄,he'.le⟩)
  by_contra! hl
  have hh : (2:ℝ)^budgetLog n m T e < 2^L := pow_lt_pow_right₀ (by norm_num) hl
  exact hh.not_ge (he'.ge.trans (logSize_bound _ _ _ _))

theorem stricter (hn : 1 ≤ n) (ht : 0 ≤ T) (he : 0 < ε) (h : budgetLog n m T ε ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ budgetLog n m T δ = L := by
  exact ⟨_,stricterValue_spec hn ht he h⟩

theorem precision_code_bound (s : ∀ k, DyadicSample k ε) (he : 0 < ε) (he' : ε ≤ 1)
    (k : ℕ) : (s k).code.natAbs ≤ 2^(1+k) :=
  sample_code_bound (s k) (show |ε| ≤ (2:ℝ)^0 by rwa [abs_of_pos he,pow_zero])

theorem input_control (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 0 ≤ T) (he : 0 < ε)
    (he' : ε ≤ 1) (a : DyadicSample 0 T) (s : ∀ k, DyadicSample k ε) :
    let L := budgetLog n m T ε
    let b := probe (fun k => (s k).code) (L+3)
    let J := calibration n m b a.code (s b).code
    b ≤ L+3 ∧ L ≤ J ∧ J ≤ L+3 ∧ ∃ δ, 0 < δ ∧ δ ≤ ε ∧ budgetLog n m T δ = J := by
  obtain ⟨_,_,_,hb⟩ := scale_bounds hn hm ht he he'
  obtain ⟨hk,hk'⟩ := probe_accepts s he hb
  have hJ := safe_scale (n:=n) (m:=m) a _ ht he hk'
  exact ⟨hk,hJ.1,hJ.2,stricter hn ht he hJ.1⟩

end CoulombDynamics.Uniform
