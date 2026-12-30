module

public import CoulombDynamics.Frame.Coarse

/-!
# Rounding the physical couplings

A unit-side kernel separates dependence on the inverse box length.
The same rounded coefficient is used at opposite transfers. Bounds on
the two-sided absolute sums are independent of the register dimension.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

theorem phase_norm (v : Lattice) (y : Fin 3 → ℝ) : ‖phase v y‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

theorem phase_fract (v : Lattice) (y : Fin 3 → ℝ) :
    phase v (fun k => Int.fract (y k)) = phase v y := by
  let z : ℤ := ∑ k, v k * ⌊y k⌋
  have he : (∑ k, (v k : ℝ) * Int.fract (y k)) = ∑ k, (v k : ℝ) * y k - (z : ℝ) := by
    simp only [z, Int.fract, mul_sub, Finset.sum_sub_distrib, Int.cast_sum, Int.cast_mul]
  rw [phase, phase, he, Complex.ofReal_sub]
  rw [show (↑(z : ℝ) : ℂ) = (z : ℂ) by push_cast; rfl]
  rw [show (-2 : ℂ) * Real.pi * Complex.I *
    ((↑(∑ k, (v k : ℝ) * y k : ℝ) : ℂ) - (z : ℂ)) =
     -2 * Real.pi * Complex.I * (↑(∑ k, (v k : ℝ) * y k : ℝ) : ℂ) +
     z * (2 * Real.pi * Complex.I) by ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem expImaginary_sub (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have h : (Complex.I * x : ℂ) = Complex.I * (↑(x-y) : ℂ) + Complex.I * y := by
    push_cast
    ring
  rw [h, Complex.exp_add, ← sub_one_mul, norm_mul, Complex.norm_exp (Complex.I * ↑y)]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y)

theorem phase_error {m : ℕ} {δ : ℝ} {y z : Fin 3 → ℝ}
    (he : ∀ k, |y k - z k| ≤ δ) {v : Lattice} (hv : v ∈ cube (2*m)) :
    ‖phase v y - phase v z‖ ≤ 48 * m * δ := by
  let t (a : Fin 3 → ℝ) := ∑ k, (v k : ℝ) * a k
  have ht : |t y - t z| ≤ 6 * m * δ := by
    unfold t
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ _k : Fin 3, (2 * (m : ℝ)) * δ)
    · apply Finset.sum_le_sum
      intro k _
      rw [← mul_sub, abs_mul]
      have hk : |(v k : ℝ)| ≤ 2 * m := by
        have hi := (natAbs_le_boxRadius v k).trans (mem_cube.mp hv)
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast hi
      exact mul_le_mul hk (he k) (abs_nonneg _) (by positivity)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith
  have hp (a : Fin 3 → ℝ) :
      phase v a = Complex.exp (Complex.I * (↑(-2 * Real.pi * t a) : ℂ)) := by
    unfold phase t
    push_cast
    congr 1
    ring
  rw [hp, hp]
  apply (expImaginary_sub _ _).trans
  rw [← mul_sub, abs_mul]
  apply le_trans (b := 8 * (6 * m * δ))
  · apply mul_le_mul _ ht (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [Real.pi_lt_four]
  · exact le_of_eq (by ring)

def unitBox (p : Parameters) : Parameters := { p with side := 1, side_ge := le_rfl }

theorem weight_unit (p : Parameters) (v : Lattice) :
    weight p v = p.side⁻¹ * weight (unitBox p) v := by
  simp only [weight, unitBox]
  split
  · simp
  · simp only [one_div, mul_one, _root_.mul_inv_rev]
    ring

theorem unitBox_weight (p p' : Parameters) (v : Lattice) :
    weight (unitBox p') v = weight (unitBox p) v := rfl

theorem inverse_side_le (p : Parameters) : p.side⁻¹ ≤ 1 := inv_le_one_of_one_le₀ p.side_ge

theorem weight_error {p p' : Parameters} {δ : ℝ} (he : |p.side⁻¹ - p'.side⁻¹| ≤ 2 * δ)
    (v : Lattice) :
    ‖(weight p v : ℂ) - weight p' v‖ ≤ 2 * δ * weight (unitBox p) v := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    weight_unit p v, weight_unit p' v, unitBox_weight p p', ← sub_mul, abs_mul,
    abs_of_nonneg (weight_nonneg _ v)]
  exact mul_le_mul_of_nonneg_right he (weight_nonneg _ _)

theorem weight_le_unit (p p' : Parameters) (v : Lattice) :
    weight p' v ≤ weight (unitBox p) v := by
  rw [weight_unit p' v, unitBox_weight p p']
  exact mul_le_of_le_one_left (weight_nonneg _ _) (inverse_side_le _)

theorem sourceAmp_error {p p' : Parameters} {δ : ℝ}
    (he : |p.side⁻¹ - p'.side⁻¹| ≤ 2 * δ)
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hab : |a - b| ≤ 2 * δ) {y z : Fin 3 → ℝ} (hy : ∀ k, |y k - z k| ≤ δ)
    {m : ℕ} {v : Lattice} (hv : v ∈ cube (2*m)) :
    ‖sourceAmp p a y v - sourceAmp p' b z v‖ ≤
      ((4 + 48 * m) * δ) * weight (unitBox p) v := by
  have h₁ := weight_error he v
  have h₂ := weight_le_unit p p' v
  have h₃ := phase_error hy hv
  let w := weight (unitBox p) v
  have hw : 0 ≤ w := weight_nonneg _ _
  have e : sourceAmp p a y v - sourceAmp p' b z v =
      -(((weight p v : ℂ) - weight p' v) * a * phase v y +
        (weight p' v : ℂ) * ((a : ℂ) - b) * phase v y +
        (weight p' v : ℂ) * b * (phase v y - phase v z)) := by
    unfold sourceAmp
    ring
  rw [e, norm_neg]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  simp only [norm_mul, phase_norm, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    Real.norm_of_nonneg (weight_nonneg p' v), Real.norm_eq_abs]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h₁
  apply le_trans (b := 2 * δ * w * 1 + w * (2 * δ) + w * 1 * (48 * m * δ))
  · unfold w at *
    gcongr
    exact (abs_nonneg _).trans h₁
  · unfold w
    exact le_of_eq (by ring)

end CoulombDynamics.Frame
