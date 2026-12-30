module

public import CoulombDynamics.Frame.EntryBound
public import CoulombDynamics.Frame.Bands
public import CoulombDynamics.Frame.Crossing

/-!
# Band splitting and local window insertion

Inverse gaps are split into disjoint open-bottom, closed-top bands.
A leaf added to either end sees the difference of the neighboring signed
cumulative gaps. We insert its window before applying any norm estimates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


variable {ι : Type*}

def pass (E : ι → ℝ) (r : ℝ) (X : Matrix ι ι ℂ) :=
  Matrix.of fun i j => if |E i - E j| ≤ r then X i j else 0

def above (E : ι → ℝ) (r : ℝ) (X : Matrix ι ι ℂ) :=
  Matrix.of fun i j => if |E i - E j| ≤ r then 0 else X i j / (↑(E i - E j) : ℂ)

def bandInv (E : ι → ℝ) (r : ℝ) (X : Matrix ι ι ℂ) :=
  Matrix.of fun i j => if r < |E i - E j| ∧ |E i - E j| ≤ 2 * r then
    X i j / (↑(E i - E j) : ℂ) else 0

theorem pass_apply (E : ι → ℝ) (r : ℝ) (X : Matrix ι ι ℂ) (i j : ι) :
    pass E r X i j = if |E i - E j| ≤ r then X i j else 0 := rfl

theorem bandInv_apply (E : ι → ℝ) (r : ℝ) (X : Matrix ι ι ℂ) (i j : ι) :
    bandInv E r X i j = if r < |E i - E j| ∧ |E i - E j| ≤ 2 * r then
      X i j / (↑(E i - E j) : ℂ) else 0 := rfl

theorem above_apply (E : ι → ℝ) (r : ℝ) (X : Matrix ι ι ℂ) (i j : ι) :
    above E r X i j = if |E i - E j| ≤ r then 0 else X i j / (↑(E i - E j) : ℂ) := rfl

theorem pass_sum {α : Type*} (E : ι → ℝ) (r : ℝ) (s : Finset α) (X : α → Matrix ι ι ℂ) :
    pass E r (∑ j ∈ s, X j) = ∑ j ∈ s, pass E r (X j) := by
  ext i k
  by_cases h : |E i - E k| ≤ r <;> simp [pass_apply, h, Matrix.sum_apply]

theorem above_split (E : ι → ℝ) (X : Matrix ι ι ℂ) {r : ℝ} (hr : 0 ≤ r) :
    above E r X = bandInv E r X + above E (2 * r) X := by
  ext i j
  simp only [above_apply, bandInv_apply, Matrix.add_apply]
  rcases le_or_gt |E i - E j| r with h | h
  · simp [h, h.not_gt, show |E i - E j| ≤ 2 * r by linarith]
  · by_cases h' : |E i - E j| ≤ 2 * r <;> simp [h.not_ge, h, h']

def bandScale (j : ℕ) : ℝ := Real.sqrt (2^j)

theorem bandScale_ge (j : ℕ) : 1 ≤ bandScale j := by
  rw [bandScale, Real.one_le_sqrt]
  exact one_le_pow₀ (by norm_num)

/-- Sum identity before discharging the final upper cutoff. -/
theorem band_partial (E : ι → ℝ) (D : ℝ) (X : Matrix ι ι ℂ) (J : ℕ) :
    invGap E D X = (∑ j ∈ Finset.range J, bandInv E (radius D (bandScale j)) X) +
      above E (D^2 * 2^J) X := by
  induction J with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one]
    rfl
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, above_split E X (show 0 ≤ D^2 * (2 : ℝ)^J by positivity),
      bandScale, dyadic_radius, add_assoc, pow_succ' (2 : ℝ) J, mul_left_comm (D^2) 2]

def Covers (E : ι → ℝ) (D : ℝ) (J : ℕ) := ∀ i j, |E i - E j| ≤ D^2 * 2^J

theorem inverse_bands {E : ι → ℝ} {D : ℝ} {J : ℕ} (hc : Covers E D J) (X : Matrix ι ι ℂ) :
    invGap E D X = ∑ j ∈ Finset.range J, bandInv E (radius D (bandScale j)) X := by
  have h : above E (D^2 * 2^J) X = 0 := by
    ext i j
    rw [above_apply, ite_eq_left (hc i j), Matrix.zero_apply]
  rw [band_partial E D X J, h, add_zero]

theorem bandInv_support {E : ι → ℝ} {r : ℝ} {X : Matrix ι ι ℂ} {i j : ι}
    (h : bandInv E r X i j ≠ 0) : r < |E i - E j| ∧ |E i - E j| ≤ 2 * r := by
  by_contra hn
  exact h (by rw [bandInv_apply, ite_eq_right hn])

variable [Fintype ι]

theorem EntryBound.pass {X : Matrix ι ι ℂ} {a : ℝ} (h : EntryBound X a)
    (E : ι → ℝ) (r : ℝ) : EntryBound (Frame.pass E r X) a := by
  apply h.attenuate
  intro i j
  rw [pass_apply]
  split <;> simp

theorem pass_mono {E : ι → ℝ} {r s a : ℝ} {X : Matrix ι ι ℂ}
    (h : EntryBound (pass E s X) a) (hrs : r ≤ s) : EntryBound (pass E r X) a := by
  apply h.attenuate
  intro i j
  by_cases hi : |E i - E j| ≤ r
  · rw [pass_apply, pass_apply, ite_eq_left hi, ite_eq_left (hi.trans hrs)]
  · rw [pass_apply, ite_eq_right hi, norm_zero]
    exact norm_nonneg _

theorem bandInv_bound {E : ι → ℝ} {r a : ℝ} {X : Matrix ι ι ℂ}
    (h : EntryBound (pass E (2 * r) X) a) (hr : 0 < r) :
    EntryBound (bandInv E r X) (r⁻¹ * a) := by
  apply h.scale (inv_nonneg.mpr hr.le)
  intro i j
  rw [bandInv_apply]
  split
  next hj =>
    rw [pass_apply, ite_eq_left hj.2, norm_div, Complex.norm_real, Real.norm_eq_abs,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hr hj.1.le
  next =>
    rw [norm_zero]
    positivity

/-- Adding the new edge on the left or the right only requires the
window determined by the two neighboring bands. -/
theorem insert_window (E : ι → ℝ) (D : ℝ) (X Y : Matrix ι ι ℂ)
    {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    pass E (2 * radius D v) (bracket (bandInv E (radius D u) X) Y) =
      pass E (2 * radius D v)
        (bracket (bandInv E (radius D u) X) (low E (window D u v) Y)) := by
  ext i j
  rw [pass_apply, pass_apply]
  split
  next hi =>
    simp only [bracket, Matrix.sub_apply, Matrix.mul_apply]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      by_cases hx : bandInv E (radius D u) X i k = 0
      · simp [hx]
      have hm := collision_window hu hv (bandInv_support hx).2 hi
      rw [show E i - E j - (E i - E k) = E k - E j by ring] at hm
      rw [low_apply, ite_eq_left hm]
    · apply Finset.sum_congr rfl
      intro k _
      by_cases hx : bandInv E (radius D u) X k j = 0
      · simp [hx]
      have hm := collision_window hu hv (bandInv_support hx).2 hi
      rw [show E i - E j - (E k - E j) = E i - E k by ring] at hm
      rw [low_apply, ite_eq_left hm]
  next => rfl

end CoulombDynamics.Frame
