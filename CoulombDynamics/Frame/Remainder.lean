module

public import CoulombDynamics.Frame.Crossing

/-!
# Remainder for the finite central interaction

The contribution beyond degree p splits into the first crossing of each
branch of the ordered expansion and the single unfiltered terminal chain.
Neither estimate multiplies by the norm of the diagonal kinetic matrix.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (E : ι → ℝ) (D : ℝ) (V : Matrix ι ι ℂ) (p : ℕ)

/-- A weighted integrand for any constant observable. -/
theorem weighted_orbit_continuous (j : ℕ) (X : Matrix ι ι ℂ) :
    Continuous (fun s => s^j • orbit E D V p X s) :=
  (continuous_id.pow j).smul (orbit_continuous E D V p X)

theorem split_rotation_integral (hV : Vᴴ = V) :
    rotated E D V p 1 - kinetic E =
      (∑ j ∈ Finset.range p, ∫ s in (0 : ℝ)..1, s^j • orbit E D V p (lowCoeff E D V j) s) +
      ∫ s in (0 : ℝ)..1, s^p • orbit E D V p (chain E D V p) s := by
  rw [rotated_integral E D V p hV]
  let f := fun (j : ℕ) (s : ℝ) => s^j • orbit E D V p (lowCoeff E D V j) s
  have hc (j : ℕ) : Continuous (f j) := weighted_orbit_continuous E D V p j _
  have hs : Continuous (fun s => ∑ j ∈ Finset.range p, f j s) :=
    continuous_finsetSum _ fun j _ => hc j
  rw [← intervalIntegral.integral_finsetSum (f := f) (fun j _ => (hc j).intervalIntegrable _ _),
    ← intervalIntegral.integral_add (hs.intervalIntegrable _ _)
      ((weighted_orbit_continuous E D V p p (chain E D V p)).intervalIntegrable _ _)]
  congr 1
  funext s
  simp only [f, retained, lowCoeff, transport_add, transport_sum, transport_smul,
    complex_power_smul, orbit]

/-- Exact discarded observable. -/
def remainder := rotated E D V p 1 - (kinetic E + central E D V p)

theorem remainder_formula (hV : Vᴴ = V) :
    remainder E D V p =
      (∑ j ∈ Finset.range p, ∫ s in (0 : ℝ)..1,
         s^j • discrepancy E D V p (p - (j + 1)) (lowCoeff E D V j) s) +
      ∫ s in (0 : ℝ)..1, s^p • orbit E D V p (chain E D V p) s := by
  rw [remainder, ← sub_sub, split_rotation_integral E D V p hV, central_integral,
    add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [discrepancy, smul_sub]
  symm
  apply intervalIntegral.integral_sub
  · exact (weighted_orbit_continuous E D V p j _).intervalIntegrable _ _
  · exact ((continuous_id.pow j).smul (conjugatePoly_continuous _ _ _)).intervalIntegrable _ _

theorem remainder_bound (hV : Vᴴ = V) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, p < n → n ≤ 2 * p → ∀ X, Nested E D V n X → ‖X‖ ≤ B) :
    ‖remainder E D V p‖ ≤ p * (((p : ℝ) + 1)^p * B) + ‖chain E D V p‖ := by
  rw [remainder_formula E D V p hV]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    trans ∑ _ ∈ Finset.range p, ((p : ℝ) + 1)^p * B
    · apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      apply norm_weighted_integral ⟨zero_le_one, le_rfl⟩ j
      intro s hs
      apply (discrepancy_bound E D V p hV hB hb
        (show j + 1 + (p - (j + 1)) = p by omega) (.start j) hs).trans
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (by omega)) hB
    · simp
  · apply norm_weighted_integral ⟨zero_le_one, le_rfl⟩ p
    intro s _
    rw [orbit, transport_norm (rotation_unitary E D V p hV s)]

theorem bracket_norm_le (X Y : Matrix ι ι ℂ) :
    ‖bracket X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq
  ring

/-- The last chain has no low-pass estimate. -/
theorem terminal_bound :
    ‖chain E D V (p + 1)‖ ≤ 2 * ‖inverseCoeff E D V p‖ * ‖V‖ :=
  bracket_norm_le _ _

end CoulombDynamics.Frame
