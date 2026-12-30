module

public import CoulombDynamics.Uniform.Reading.Accuracy

/-!
# Cost stability when a large box is represented by a finite cap
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Reading

open Execution Model CoulombDynamics.Frame

variable {p : Parameters} {T ε : ℝ} {n m g C L b K : ℕ} {x : Reading}

theorem rate_close (s : Supply p T) (n m b : ℕ) :
    rate n m ((capture s b).model b) ≤ rate n m p + n*(m*(2*unitError b)) := by
  let q := (capture s b).model b
  have he : q.side⁻¹ ≤ p.side⁻¹ + 2*unitError b := by
    linarith [(abs_le.mp (side_error s b)).1]
  have hΛ : q.cutoff m ≤ p.cutoff m + m*(2*unitError b) := by
    simp only [Parameters.cutoff,div_eq_mul_inv,← mul_add]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  unfold rate
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rcases le_total (n:ℝ) (p.cutoff m) with h|h
  · rw [min_eq_left h]
    have := unitError_pos b
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans hΛ

theorem Matches.extra (h : Matches x n m C L p T ε) :
    T*((n:ℝ)*(m*(2*unitError (digits C L)))) ≤ 1 := by
  obtain ⟨hn,hm,ht,_⟩ := h.legal.scale
  have hw := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.lower
  have ht' : T ≤ (2:ℝ)^L := (le_add_of_nonneg_left zero_le_one).trans (ht.trans hw)
  have ht₀ := h.legal.time
  rw [unitError]
  have hd : L+(L+(L+1)) ≤ digits C L := by unfold digits roundingBits; omega
  have h' : T*(n*(m*(2:ℝ))) ≤ 2^digits C L := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) hd)
    rw [pow_add,pow_add,pow_add,pow_one]
    exact mul_le_mul ht' (mul_le_mul (hn.trans hw)
      (mul_le_mul_of_nonneg_right (hm.trans hw) (by norm_num))
      (by positivity) (by positivity)) (by positivity) (by positivity)
  field_simp
  linarith

theorem Matches.cost (h : Matches x n m C L p T ε) {t : ℝ} (ht : t ≤ T) :
    t * rate n m (x.model (digits C L)) ≤ T * rate n m p + 1 := by
  obtain ⟨s,rfl⟩ := h.observed
  refine (mul_le_mul ht (rate_close s n m (digits C L)) (rate_nonneg _ _ _)
    h.legal.time).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl h.extra

theorem Matches.finalCost (h : Matches x n m C L p T ε) (a : ℕ) :
    let b := digits C L
    gateBound a n m (x.model b) (x.time b) ≤ gateBound (2*a) n m p T := by
  obtain ⟨s,rfl⟩ := h.observed
  intro b
  unfold gateBound
  push_cast
  have hu := h.cost (time_le s h.legal.time (digits C L))
  have hn := mul_nonneg h.legal.time (rate_nonneg n m p)
  rw [show 2*(a:ℝ)*n*(1+T*rate n m p) = a*(n:ℝ)*(2*(1+T*rate n m p)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold b
  linarith

theorem Matches.returnCost (h : Matches x n m C L p T ε) (a : ℕ) (hk : 1 ≤ K) :
    returnBound a n m K (x.model (digits C L)) T ≤ returnBound (2*a) n m K p T := by
  unfold returnBound
  push_cast
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hn := mul_nonneg h.legal.time (rate_nonneg n m p)
  rw [show 2*(a:ℝ)*n*((K:ℝ)+T*rate n m p) = a*(n:ℝ)*(2*(K+T*rate n m p)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [h.cost le_rfl]

end CoulombDynamics.Uniform.Reading
