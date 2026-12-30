module

public import CoulombDynamics.Uniform.Reading.Fields

/-!
# Bounds after observing a capped box length
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Reading

open Model CoulombDynamics.Frame

open scoped Matrix.Norms.L2Operator

variable {p : Parameters} {T : ℝ} {b : ℕ}

theorem side_error (s : Supply p T) (b : ℕ) :
    |p.side⁻¹ - ((capture s b).model b).side⁻¹| ≤ 2 * unitError b := by
  have h : 1 ≤ min p.side ((2:ℝ)^b) := le_min p.side_ge (one_le_pow₀ (by norm_num))
  exact (abs_sub_le _ (min p.side ((2:ℝ)^b))⁻¹ _).trans
    ((add_le_add (clip_error p.side_ge b) (inv_error h (s.box b))).trans_eq (two_mul _).symm)

theorem scale_error (b : ℕ) : 64 * unitError (b+6) = unitError b := by
  unfold unitError
  rw [pow_add]
  field_simp
  norm_num

theorem smaller (b : ℕ) : unitError (b+6) ≤ unitError b := by
  linarith [unitError_pos (b+6), scale_error b]

theorem prefactor_error (s : Supply p T) (b : ℕ) :
    |physicalPrefactor p - physicalPrefactor ((capture s (b+6)).model (b+6))| ≤
      2 * unitError b := by
  let q := (capture s (b+6)).model (b+6)
  have h₁ : |p.side⁻¹ + q.side⁻¹| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (inv_nonneg.mpr p.side_pos.le)
      (inv_nonneg.mpr q.side_pos.le))]
    linarith [inverse_side_le p,inverse_side_le q]
  have h₂ : |2 * Real.pi^2| ≤ 32 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [Real.pi_lt_four,Real.pi_pos]
  change |physicalPrefactor p - physicalPrefactor q| ≤ _
  rw [prefactor_eq,prefactor_eq,← mul_sub,sq_sub_sq,abs_mul,abs_mul (p.side⁻¹+q.side⁻¹)]
  apply (mul_le_mul h₂ (mul_le_mul h₁ (side_error s (b+6))
    (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)).trans
  linarith [scale_error b]

theorem kinetic_estimate {n m g : ℕ} (s : Supply p T) (b : ℕ) :
    ‖(Model.A p : Op n m g) - Model.A ((capture s (b+6)).model (b+6))‖ ≤
      6 * n * (m : ℝ)^2 * unitError b := by
  let q := (capture s (b+6)).model (b+6)
  have h : |physicalPrefactor p - physicalPrefactor q| ≤ 2 * unitError b := prefactor_error s b
  rcases le_total (physicalPrefactor q) (physicalPrefactor p) with he|he
  · exact kinetic_error he (abs_le.mp h).2
  · rw [norm_sub_rev]
    rw [abs_sub_comm] at h
    exact kinetic_error he (abs_le.mp h).2

end CoulombDynamics.Uniform.Reading
