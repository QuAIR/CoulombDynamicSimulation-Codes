module

public import CoulombDynamics.Uniform.Reciprocal

/-!
# Constructing the kinetic coefficient from the same box input
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

variable {x : ℝ} {b : ℕ} {p : Parameters}

theorem square_error (hx : 0 ≤ x) (h : x ≤ 4) (s : DyadicSample b x) :
    |x^2-s.down^2| ≤ 16*unitError b := by
  rw [sq_sub_sq,abs_mul]
  have ht : |x+s.down| ≤ 8 := by
    rw [abs_of_nonneg (add_nonneg hx s.nonneg)]
    linarith [s.le hx]
  apply le_trans _ (show (2*unitError b)*8 ≤ 16*unitError b by linarith)
  rw [mul_comm]
  exact mul_le_mul (s.abs_error hx) ht (abs_nonneg _)
      (by have := unitError_pos b; positivity)

/-- Only integer arithmetic on b+11 fractional bits and one rounding. -/
def prefactorRat (b : ℕ) (z : ℤ) :=
  2 * downRat (b+11) (piSample (b+11)).code ^ 2 * downRat (b+11) z ^ 2

theorem prefactorRat_error (s : DyadicSample (b+11) p.side⁻¹) :
    |physicalPrefactor p - (prefactorRat b s.code : ℝ)| ≤ unitError b / 2 := by
  let a := piSample (b+11)
  have ha := square_error Real.pi_pos.le Real.pi_lt_four.le a
  have hb : 0 ≤ p.side⁻¹ := inv_nonneg.mpr p.side_pos.le
  have h₁ := inverse_side_le p
  have hc := square_error hb (show p.side⁻¹ ≤ 4 by linarith) s
  have hd : |(p.side⁻¹)^2| ≤ 1 := by
    rw [abs_of_nonneg (_root_.sq_nonneg _)]
    exact pow_le_one₀ hb h₁
  have he : |a.down^2| ≤ 16 := by
    rw [abs_of_nonneg (_root_.sq_nonneg _)]
    nlinarith [a.le Real.pi_pos.le,a.nonneg,Real.pi_lt_four]
  rw [prefactor_eq,prefactorRat,Rat.cast_mul,Rat.cast_mul,Rat.cast_pow,Rat.cast_pow,
    Rat.cast_ofNat,downRat_cast,downRat_cast]
  let e := unitError (b+11)
  have hp : 0 < e := unitError_pos _
  have hu : 2*(16*e*1+16*(16*e)) ≤ unitError b/2 := by
    unfold e unitError
    rw [pow_add]
    field_simp
    norm_num
  rw [show 2*Real.pi^2*(p.side⁻¹)^2 - 2*a.down^2*s.down^2 =
      2*((Real.pi^2-a.down^2)*(p.side⁻¹)^2+a.down^2*((p.side⁻¹)^2-s.down^2)) by ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ hu
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hd (abs_nonneg _) (show 0 ≤ 16*e by positivity))
    (mul_le_mul he hc (abs_nonneg _) (by norm_num))

def prefactorSample (s : DyadicSample (b+11) p.side⁻¹) :
    DyadicSample b (physicalPrefactor p) :=
  ⟨nearest b (prefactorRat b s.code), nearest_close (prefactorRat_error s)⟩

end CoulombDynamics.Uniform
