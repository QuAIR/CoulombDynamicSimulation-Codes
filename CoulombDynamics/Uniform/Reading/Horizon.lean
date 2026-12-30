module

public import CoulombDynamics.Uniform.Reading.Counts
public import CoulombDynamics.Returns.Precision

/-!
# Uniform control of the auxiliary precision and the horizon
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Reading

open Model CoulombDynamics.Frame

variable {p : Parameters} {T ε : ℝ} {n m C L : ℕ} {x : Reading}

/-- This dyadic upper horizon is used for timing the provider.
The emitted word still stops at the indicated observations. -/
def horizon (x : Reading) (b : ℕ) := x.time b+1

theorem digits_pos (C L : ℕ) : 1 ≤ digits C L := by unfold digits; omega

theorem Matches.horizon (h : Matches x n m C L p T ε) :
    T ≤ x.horizon (digits C L) ∧ x.horizon (digits C L) ≤ T+1 := by
  obtain ⟨s,rfl⟩ := h.observed
  unfold Reading.horizon
  constructor
  · have h₁ := (abs_le.mp (time_error s h.legal.time (digits C L))).2
    linarith [narrow (digits_pos C L)]
  · exact add_le_add (time_le s h.legal.time _) le_rfl

theorem Possible.instance_time (h : Possible x n m C L) :
    let b := digits C L
    FinalTime.Instance (x.model b) n m (2*C) (x.time b) (tolerance L) := by
  obtain ⟨p,T,ε,h⟩ := h
  obtain ⟨s,rfl⟩ := h.observed
  exact ⟨admissible s (digits_pos C L) h.legal.admissible,h.legal.electrons,h.legal.cutoff,
    time_nonneg _ _,tolerance_pos _,tolerance_lt _⟩

theorem Possible.instance_horizon (h : Possible x n m C L) :
    let b := digits C L
    FinalTime.Instance (x.model b) n m (2*C) (x.horizon b) (tolerance L) := by
  have hi := h.instance_time
  exact ⟨hi.admissible,hi.electrons,hi.cutoff,add_nonneg hi.time zero_le_one,
    hi.accuracy,hi.tol⟩

theorem Matches.at_duration (h : Matches x n m C L p T ε) :
    FinalTime.Instance (x.model (digits C L)) n m (2*C) T (tolerance L) :=
  ⟨(Possible.instance_time ⟨p,T,ε,h⟩).admissible,h.legal.electrons,h.legal.cutoff,
    h.legal.time,tolerance_pos _,tolerance_lt _⟩

theorem upper_log (h : Matches x n m C L p T ε) {t : ℝ} (ht : t ≤ T+1) :
    budgetLog n m t (tolerance L) ≤ 2*L+5 := by
  have h₁ := h.legal.time
  have h₂ := h.legal.accuracy
  have h₃ := h.legal.le_one
  have ht' : 1+t ≤ 2*(1+T) := by linarith
  have hl := (budgetLog_le.mp h.lower).2
  have hle : (n:ℝ)*modes m*(1+T) ≤ (n:ℝ)*modes m*(1+T)/ε :=
    le_div_self (by positivity) h₂ h₃
  have hu : 4 + (n:ℝ)*modes m*(1+T) ≤ 2^L :=
    (add_le_add le_rfl hle).trans hl
  have hw : 1 ≤ (2:ℝ)^(L+4) := one_le_pow₀ (by norm_num)
  have hh := mul_le_mul_of_nonneg_left ht'
    (by positivity : 0 ≤ (n:ℝ)*modes m)
  apply budgetLog_le.mpr
  refine ⟨by omega,?_⟩
  have hi : (2:ℝ)^(2*L+5) = 2^L * 2 * 2^(L+4) := by
    rw [show 2*L+5 = L+1+(L+4) by omega,pow_add _ (L+1) (L+4),pow_succ _ L]
  rw [logSize,tolerance,unitError,one_div,div_inv_eq_mul,hi]
  linarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^(L+4)),
    mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (2:ℝ)^(L+4))]

theorem Possible.logs (h : Possible x n m C L) :
    let b := digits C L
    budgetLog n m (x.time b) (tolerance L) ≤ 2*L+5 ∧
    budgetLog n m (x.horizon b) (tolerance L) ≤ 2*L+5 := by
  obtain ⟨p,T,ε,h⟩ := h
  have hh := h.horizon.2
  exact ⟨upper_log h ((le_add_of_nonneg_right zero_le_one).trans hh),upper_log h hh⟩

end CoulombDynamics.Uniform.Reading
