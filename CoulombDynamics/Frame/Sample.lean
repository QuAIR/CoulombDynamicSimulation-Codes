module

public import CoulombDynamics.Frame.Perturbation

/-!
# Rounding from scalar answers

An input answer need not be the exact truncation. A one-unit downward
shift and clipping restore the monotone bounds used by the schedule.
The lower clamp on the kinetic prefactor protects window coverage.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

def unitError (b : ℕ) : ℝ := 1 / (2:ℝ)^b

theorem unitError_pos (b : ℕ) : 0 < unitError b := by unfold unitError; positivity

structure DyadicSample (b : ℕ) (x : ℝ) where
  code : ℤ
  close : |x - gridValue b code| ≤ unitError b

namespace DyadicSample

variable {x : ℝ} {b : ℕ} (a : DyadicSample b x)

def ofFloor (b : ℕ) (x : ℝ) : DyadicSample b x where
  code := floorCode b x
  close := (abs_of_nonneg (floorCode_error b x).1).le.trans (floorCode_error b x).2.le

def down : ℝ := max 0 (gridValue b a.code - unitError b)

theorem down_code : a.down = gridValue b (max 0 (a.code - 1)) := by
  unfold down gridValue unitError
  rw [← sub_div, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_one,
    ← max_div_div_right (by positivity : (0 : ℝ) ≤ 2^b), zero_div]

theorem nonneg : 0 ≤ a.down := le_max_left _ _

theorem le (hx : 0 ≤ x) : a.down ≤ x :=
  max_le hx (by linarith [(abs_le.mp a.close).1])

theorem error : x - a.down ≤ 2 * unitError b := by
  have h : gridValue b a.code - unitError b ≤ a.down := le_max_right _ _
  linarith [(abs_le.mp a.close).2]

theorem abs_error (hx : 0 ≤ x) : |x - a.down| ≤ 2 * unitError b := by
  rw [abs_of_nonneg (sub_nonneg.mpr (a.le hx))]
  exact a.error

end DyadicSample

structure ScalarSample (p : Parameters) (T : ℝ) (b : ℕ) where
  coarse : CoarseCharges p
  inverse : DyadicSample b p.side⁻¹
  prefactor : DyadicSample b (physicalPrefactor p)
  time : DyadicSample b T
  charge : ∀ i, DyadicSample b (p.charge i)
  position : ∀ i k, DyadicSample b (Int.fract (p.position i k))

theorem prefactor_eq (p : Parameters) :
    physicalPrefactor p = 2 * Real.pi^2 * (p.side⁻¹)^2 := by
  rw [physicalPrefactor, div_eq_mul_inv, inv_pow]

theorem prefactor_nonnegative (p : Parameters) : 0 ≤ physicalPrefactor p := by
  rw [prefactor_eq]
  positivity

theorem prefactor_upper (p : Parameters) : physicalPrefactor p ≤ 32 * p.side⁻¹ := by
  rw [prefactor_eq]
  have hβ : 0 ≤ p.side⁻¹ := inv_nonneg.mpr p.side_pos.le
  apply mul_le_mul _ _ (_root_.sq_nonneg _) (by norm_num)
  · nlinarith [Real.pi_lt_four, Real.pi_pos]
  · exact sq_le hβ (inverse_side_le p)

theorem prefactor_le (p : Parameters) : physicalPrefactor p ≤ 32 :=
  (prefactor_upper p).trans (mul_le_of_le_one_right (by norm_num) (inverse_side_le p))

namespace ScalarSample

def ofFloor (p : Parameters) (T : ℝ) (b : ℕ) : ScalarSample p T b where
  coarse := {
    code := fun i => floorCode 0 (p.charge i)
    close := fun i => by
      simpa [DyadicSample.ofFloor, gridValue, unitError] using
        (DyadicSample.ofFloor 0 (p.charge i)).close }
  inverse := .ofFloor b _
  prefactor := .ofFloor b _
  time := .ofFloor b _
  charge _ := .ofFloor b _
  position _ _ := .ofFloor b _

variable {p : Parameters} {T : ℝ} {b : ℕ} (r : ScalarSample p T b)

abbrev Replica := r.coarse.Replica

def records (n : ℕ) := recordCount n r.Replica

theorem records_bounds {n C : ℕ} (hn : 1 ≤ n) (h : p.Admissible n C) :
    2 ≤ r.records n ∧ r.records n ≤ (2 + 3*C)*n :=
  ⟨r.coarse.size_lower hn, r.coarse.size_upper hn h⟩

def table : Charges r.Replica :=
  r.coarse.table (fun i => (r.charge i).down)
    (fun i k => gridValue b (r.position i k).code)
    (fun i => (r.charge i).nonneg) (fun i => (r.charge i).le (p.charge_pos i).le)

theorem table_close : TableClose r.coarse.exactTable r.table (unitError b) := by
  constructor
  · rintro (_ | ⟨i,k⟩)
    · simp only [CoarseCharges.exactTable, CoarseCharges.table, table, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (unitError_pos b).le
    · change |p.charge i / r.coarse.copies i - (r.charge i).down / r.coarse.copies i| ≤ _
      have h : (1:ℝ) ≤ r.coarse.copies i := by
        exact_mod_cast (Nat.succ_le_of_lt (r.coarse.copies_pos i))
      rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (r.coarse.copies i))]
      exact (div_le_self (abs_nonneg _) h).trans ((r.charge i).abs_error (p.charge_pos i).le)
  · rintro (_ | ⟨i,k⟩) j
    · simp [CoarseCharges.exactTable, CoarseCharges.table, table, (unitError_pos b).le]
    · exact (r.position i j).close

def beta := r.inverse.down

theorem beta_nonneg : 0 ≤ r.beta := r.inverse.nonneg

theorem beta_le : r.beta ≤ p.side⁻¹ := r.inverse.le (inv_nonneg.mpr p.side_pos.le)

theorem beta_bound : r.beta ≤ 1 := r.beta_le.trans (inverse_side_le p)

theorem beta_error : |p.side⁻¹ - r.beta| ≤ 2 * unitError b :=
  r.inverse.abs_error (inv_nonneg.mpr p.side_pos.le)

def kappa := max (4 * r.beta^2) r.prefactor.down

theorem kappa_nonneg : 0 ≤ r.kappa := r.prefactor.nonneg.trans (le_max_right _ _)

theorem kappa_le : r.kappa ≤ physicalPrefactor p := by
  apply max_le _ (r.prefactor.le (prefactor_nonnegative p))
  rw [prefactor_eq]
  exact mul_le_mul (by nlinarith [Real.pi_gt_three])
    (pow_le_pow_left₀ r.beta_nonneg r.beta_le _) (_root_.sq_nonneg _) (by positivity)

theorem kappa_bound : r.kappa ≤ 32 := r.kappa_le.trans (prefactor_le p)

theorem kappa_error : physicalPrefactor p - r.kappa ≤ 2 * unitError b :=
  (sub_le_sub_left (le_max_right _ _) _).trans r.prefactor.error

/-- The zero inverse branch is handled separately by the empty program. -/
def box (h : 0 < r.beta) : Parameters :=
  { p with side := r.beta⁻¹, side_ge := (one_le_inv₀ h).mpr r.beta_bound }

theorem box_inverse (h : 0 < r.beta) : (r.box h).side⁻¹ = r.beta := inv_inv _

theorem box_close (h : 0 < r.beta) :
    |p.side⁻¹ - (r.box h).side⁻¹| ≤ 2 * unitError b := by
  rw [r.box_inverse]
  exact r.beta_error

theorem box_window (h : 0 < r.beta) : 4 ≤ r.kappa * (r.box h).side ^ 2 := by
  change 4 ≤ _ * (r.beta⁻¹)^2
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact le_max_left _ _

theorem cutoff_le (h : 0 < r.beta) (m : ℕ) : (r.box h).cutoff m ≤ p.cutoff m := by
  rw [Parameters.cutoff, Parameters.cutoff, div_eq_mul_inv, div_eq_mul_inv, r.box_inverse]
  exact mul_le_mul_of_nonneg_left r.beta_le (Nat.cast_nonneg _)

end ScalarSample
end CoulombDynamics.Frame
