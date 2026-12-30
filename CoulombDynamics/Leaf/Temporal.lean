module

public import CoulombDynamics.Leaf.Catalog
public import CoulombDynamics.Leaf.Recovery

/-!
# Speed bounds for time-dependent blocks

The support selector controls entry sums as well as the operator norm.
This permits a speed estimate for interaction-picture phases directly
from the largest possible kinetic gap, without a dimension factor.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {A L d T : ℝ}
  {X : Matrix ι ι ℂ}

theorem Scaled.entries (B : Scaled ι α A X) (ha : 0 ≤ A) : EntryBound X A := by
  classical
  rw [← B.eval]
  simpa only [mul_one] using (B.path.matrix_bound B.path.bound zero_le_one).smul_real ha

theorem gapPhase_sub (d t u x : ℝ) :
    ‖gapPhase d t x - gapPhase d u x‖ ≤ |d⁻¹| * |x| * |t-u| := by
  have he (y : ℝ) : gapPhase d y x = Complex.exp (Complex.I * (↑(d⁻¹*y*x) : ℂ)) := by
    rw [gapPhase, mul_assoc, Complex.ofReal_mul (d⁻¹*y) x]
  rw [he, he]
  apply (expImaginary_sub _ _).trans_eq
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, mul_right_comm]

def Pictured (E : ι → ℝ) (d : ℝ) (F : ℝ → Matrix ι ι ℂ) :=
  ∀ t i j, F t i j = gapPhase d t (E i - E j) * F 0 i j

variable {E : ι → ℝ} {F : ℝ → Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem Pictured.smul (h : Pictured E d F) (r : ℝ) : Pictured E d (fun t => r • F t) := by
  intro t i j
  dsimp only
  rw [Matrix.smul_apply, Matrix.smul_apply, h, mul_smul_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem Pictured.sum {β : Type*} {B : β → ℝ → Matrix ι ι ℂ} (s : Finset β)
    (h : ∀ a, Pictured E d (B a)) :
    Pictured E d (fun t => ∑ a ∈ s, B a t) := by
  intro t i j
  dsimp only
  rw [Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => h a t i j

theorem pictured_normalized (E : ι → ℝ) (d : ℝ) (X : Matrix ι ι ℂ) :
    Pictured E d (normalized (kinetic E) X d) := by
  intro t i j
  rw [normalized_kinetic_apply, normalized_kinetic_apply, mul_smul_comm]
  simp [gapPhase, mul_left_comm]

theorem Pictured.speed (h : Pictured E d F) (h₀ : EntryBound (F 0) A)
    (hL : ∀ i j, |d⁻¹| * |E i - E j| ≤ L) (hL' : 0 ≤ L) (T : ℝ) :
    Grid.Speed F T (L*A) := by
  intro t _ u _
  rw [mul_right_comm]
  apply EntryBound.opNorm
  apply h₀.scale (by positivity)
  intro i j
  rw [Matrix.sub_apply, h t, h u, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right ((gapPhase_sub d t u _).trans
    (mul_le_mul_of_nonneg_right (hL i j) (abs_nonneg _))) (norm_nonneg _)

theorem monomial_sub {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    {j q : ℕ} (hj : j < q) :
    ‖(-(x:ℂ)^j) - (-(y:ℂ)^j)‖ ≤ q * |x-y| := by
  rw [neg_sub_neg, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  apply (abs_pow_sub_pow_le x y j).trans
  rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1, mul_comm (q:ℝ)]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (le_max_of_le_left hx.1)
    (max_le hx.2 hy.2))).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) (abs_nonneg _))

theorem polynomial_speed {q : ℕ} {Z : ℕ → Matrix ι ι ℂ}
    (hF : ∀ t, F t = ∑ j ∈ Finset.range q, (-(t:ℂ)^j) • Z j)
    (hZ : ∀ j < q, ‖Z j‖ ≤ A) :
    Grid.Speed F 1 ((q:ℝ)^2 * A) := by
  intro x hx y hy
  rw [hF, hF, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range q, ((q:ℝ) * |x-y| * A) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← sub_smul, norm_smul]
      exact mul_le_mul (monomial_sub hx hy (Finset.mem_range.mp hj)) (hZ j (Finset.mem_range.mp hj))
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end CoulombDynamics.Leaf
