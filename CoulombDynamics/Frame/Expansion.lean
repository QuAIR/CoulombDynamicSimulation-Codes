module

public import CoulombDynamics.Frame.Rotation

/-!
# Truncation by total coupling degree

At fixed X the coefficient of degree d in its conjugate by the frame is
obtained by integrating lower orders of each commutator. Each step divides
by the new positive total degree. The error recurrence below keeps exact
conjugation on the first step that would exceed the remaining degree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


/-- The two orders of summation for a finite triangle of nonnegative indices. -/
theorem triangle_sum {M : Type*} [AddCommMonoid M] (q : ℕ) (f : ℕ → ℕ → M) :
    (∑ n ∈ Finset.range q, ∑ j ∈ Finset.range (n + 1), f j (n - j)) =
      ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range (q - j), f j i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => f j (q - j)),
      Finset.sum_range_succ (fun j => ∑ i ∈ Finset.range (q + 1 - j), f j i),
      Nat.sub_self, show q + 1 - q = 1 by omega, Finset.sum_range_one, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show q + 1 - j = q - j + 1 by omega, Finset.sum_range_succ]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integrating a monomial multiplying a fixed matrix. -/
theorem integrate_power (n : ℕ) (X : Matrix ι ι ℂ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, s^n • X) =
      t^(n + 1) • (((n : ℝ) + 1)⁻¹ • X) := by
  rw [intervalIntegral.integral_smul_const, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero, div_eq_mul_inv, smul_smul]

omit [DecidableEq ι] [Fintype ι] in
theorem complex_power_smul (t : ℝ) (k : ℕ) (X : Matrix ι ι ℂ) :
    ((t : ℂ)^k) • X = t^k • X := by
  ext i j
  simp [Complex.real_smul]

/-- A shorthand for the homogeneous inverse components of the generator. -/
def inverseCoeff (E : ι → ℝ) (D : ℝ) (V : Matrix ι ι ℂ) (j : ℕ) :=
  invGap E D (chain E D V j)

/-- The unique low-pass chain in each term of the central interaction. -/
def lowCoeff (E : ι → ℝ) (D : ℝ) (V : Matrix ι ι ℂ) (j : ℕ) :=
  low E D (chain E D V j)

variable (K : ℕ → Matrix ι ι ℂ)

/-- Coefficients of conjugation of a constant observable, indexed by the
degree added to it. All integration weights are positive. -/
def conjugateCoeff : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ
  | 0, X => X
  | n + 1, X => ((n : ℝ) + 1)⁻¹ •
      ∑ j ∈ Finset.range (n + 1), conjugateCoeff (n - j) (bracket (K j) X)
termination_by n _ => n
decreasing_by omega

omit [DecidableEq ι] in
@[simp] theorem conjugateCoeff_zero (X : Matrix ι ι ℂ) : conjugateCoeff K 0 X = X :=
  by rw [conjugateCoeff]

omit [DecidableEq ι] in
theorem conjugateCoeff_succ (n : ℕ) (X : Matrix ι ι ℂ) :
    conjugateCoeff K (n + 1) X = ((n : ℝ) + 1)⁻¹ •
      ∑ j ∈ Finset.range (n + 1), conjugateCoeff K (n - j) (bracket (K j) X) := by
  rw [conjugateCoeff]

/-- Conjugation to a specified remaining degree, at coupling t. -/
def conjugatePoly (q : ℕ) (X : Matrix ι ι ℂ) (t : ℝ) :=
  ∑ n ∈ Finset.range (q + 1), t^n • conjugateCoeff K n X

omit [DecidableEq ι] in
theorem conjugatePoly_continuous (q : ℕ) (X : Matrix ι ι ℂ) :
    Continuous (conjugatePoly K q X) := by
  unfold conjugatePoly
  fun_prop

theorem integrate_poly (q j : ℕ) (X : Matrix ι ι ℂ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, s^j • conjugatePoly K q X s) =
      ∑ i ∈ Finset.range (q + 1), t^(j + i + 1) •
        (((↑(j + i) : ℝ) + 1)⁻¹ • conjugateCoeff K i X) := by
  simp only [conjugatePoly, Finset.smul_sum, smul_smul, ← pow_add]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i (s : ℝ) => s^(j + i) • conjugateCoeff K i X) (by
      intro i _
      exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [integrate_power, smul_smul]


/-- Sum of the integrated terms at degree n+1 for a homogeneous input family. -/
def integratedCoeff (Y : ℕ → Matrix ι ι ℂ) (n : ℕ) :=
  ((n : ℝ) + 1)⁻¹ • ∑ j ∈ Finset.range (n + 1), conjugateCoeff K (n - j) (Y j)

theorem integrated_triangle (Y : ℕ → Matrix ι ι ℂ) (q : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.range q, t^(n + 1) • integratedCoeff K Y n) =
      ∑ j ∈ Finset.range q, ∫ s in (0 : ℝ)..t,
        s^j • conjugatePoly K (q - (j + 1)) (Y j) s := by
  let f := fun j i : ℕ => t^(j + i + 1) • (((↑(j + i) : ℝ) + 1)⁻¹ •
    conjugateCoeff K i (Y j))
  trans ∑ n ∈ Finset.range q, ∑ j ∈ Finset.range (n + 1), f j (n - j)
  · apply Finset.sum_congr rfl
    intro n _
    rw [integratedCoeff, Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    unfold f
    rw [Nat.add_sub_of_le (show j ≤ n by omega)]
  · rw [triangle_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [show q - j = q - (j + 1) + 1 by omega]
    exact (integrate_poly K _ _ _ _).symm

theorem conjugatePoly_step (q : ℕ) (X : Matrix ι ι ℂ) (t : ℝ) :
    conjugatePoly K q X t = X + ∑ j ∈ Finset.range q,
      ∫ s in (0 : ℝ)..t, s^j • conjugatePoly K (q - (j + 1)) (bracket (K j) X) s := by
  rw [conjugatePoly, Finset.sum_range_succ', pow_zero, one_smul, conjugateCoeff_zero, add_comm]
  rw [← integrated_triangle K (fun j => bracket (K j) X)]
  simp only [conjugateCoeff_succ, integratedCoeff]

omit [DecidableEq ι] in
theorem conjugateCoeff_hermitian (hK : ∀ j, (K j)ᴴ = -K j) (n : ℕ)
    (X : Matrix ι ι ℂ) (hX : Xᴴ = X) :
    (conjugateCoeff K n X)ᴴ = conjugateCoeff K n X := by
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    cases n with
    | zero => simpa using hX
    | succ n =>
      rw [conjugateCoeff_succ, conjTranspose_smul, star_trivial, conjTranspose_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply ih (n - j) (by omega)
      rw [bracket_adjoint, hX, hK]
      simp [bracket]
      abel

omit [DecidableEq ι] in
theorem integratedCoeff_hermitian (hK : ∀ j, (K j)ᴴ = -K j)
    (Y : ℕ → Matrix ι ι ℂ) (hY : ∀ j, (Y j)ᴴ = Y j) (n : ℕ) :
    (integratedCoeff K Y n)ᴴ = integratedCoeff K Y n := by
  rw [integratedCoeff, conjTranspose_smul, star_trivial, conjTranspose_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => conjugateCoeff_hermitian K hK _ _ (hY j)

variable (E : ι → ℝ) (D : ℝ) (V : Matrix ι ι ℂ) (p : ℕ)

/-- The finite central interaction, retaining only terms of degrees one through p. -/
def central := ∑ n ∈ Finset.range p,
  integratedCoeff (inverseCoeff E D V) (lowCoeff E D V) n

omit [DecidableEq ι] in
theorem inverseCoeff_adjoint (hV : Vᴴ = V) (j : ℕ) :
    (inverseCoeff E D V j)ᴴ = -inverseCoeff E D V j := by
  rw [inverseCoeff, invGap_adjoint, chain_adjoint E D V hV]

omit [DecidableEq ι] in
theorem lowCoeff_adjoint (hV : Vᴴ = V) (j : ℕ) :
    (lowCoeff E D V j)ᴴ = lowCoeff E D V j := by
  rw [lowCoeff, low_adjoint, chain_adjoint E D V hV]

omit [DecidableEq ι] in
theorem central_hermitian (hV : Vᴴ = V) : (central E D V p)ᴴ = central E D V p := by
  rw [central, conjTranspose_sum]
  exact Finset.sum_congr rfl fun n _ => integratedCoeff_hermitian _
    (inverseCoeff_adjoint E D V hV) _ (lowCoeff_adjoint E D V hV) n

theorem central_integral :
    central E D V p = ∑ j ∈ Finset.range p, ∫ s in (0 : ℝ)..1,
      s^j • conjugatePoly (inverseCoeff E D V) (p - (j + 1)) (lowCoeff E D V j) s := by
  simpa only [central, one_pow, one_smul] using
    integrated_triangle (inverseCoeff E D V) (lowCoeff E D V) p 1

end CoulombDynamics.Frame
