module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Clean recovery by three calls

The input and output embeddings may have different ranges. All errors below are
L² operator norms on the full output register, including the signal. In particular,
the norm estimate does not discard leakage or allow a change of phase.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open scoped Matrix Matrix.Norms.L2Operator

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- A reflection that changes the sign on the range of the isometry `E`. -/
def reflection (E : Matrix κ ι ℂ) : Matrix κ κ ℂ :=
  1 - (2 : ℂ) • (E * Eᴴ)

/-- Rightmost gate first. The opposite signs of the two reflections fix the phase. -/
def threeCalls (W : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ) : Matrix κ κ ℂ :=
  W * (-reflection A) * Wᴴ * reflection B * W

/-- The signal block recovered from an initial overlap of `M / 2`. -/
def cubic (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 : ℂ)⁻¹ • (M * ((3 : ℂ) • 1 - Mᴴ * M))

omit [Fintype ι] [DecidableEq ι] [DecidableEq μ] in
/-- Postcomposition by an isometry preserves every Gram matrix. -/
theorem gram_left (V : Matrix μ κ ℂ) (A B : Matrix κ ι ℂ) (hv : Vᴴ * V = 1) :
    (V * A)ᴴ * (V * B) = Aᴴ * B := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hv,
    Matrix.one_mul]

omit [Fintype ι] [DecidableEq μ] in
theorem gram_comp (V : Matrix μ κ ℂ) (A : Matrix κ ι ℂ)
    (hv : Vᴴ * V = 1) (ha : Aᴴ * A = 1) : (V * A)ᴴ * (V * A) = 1 :=
  (gram_left V A A hv).trans ha

omit [DecidableEq ι] [Fintype κ] in
theorem reflection_adjoint (E : Matrix κ ι ℂ) : (reflection E)ᴴ = reflection E := by
  simp [reflection]

theorem reflection_unitary (E : Matrix κ ι ℂ) (he : Eᴴ * E = 1) :
    (reflection E)ᴴ * reflection E = 1 := by
  have hproj : (E * Eᴴ) * (E * Eᴴ) = E * Eᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, he, Matrix.one_mul]
  rw [reflection_adjoint]
  simp only [reflection, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hproj]
  module

theorem threeCalls_unitary (W : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ)
    (hw : Wᴴ * W = 1) (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    (threeCalls W A B)ᴴ * threeCalls W A B = 1 := by
  have hwa : (Wᴴ)ᴴ * Wᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hw
  have hra : (-reflection A)ᴴ * (-reflection A) = 1 := by
    rw [Matrix.conjTranspose_neg, neg_mul_neg]
    exact reflection_unitary A ha
  exact gram_comp _ _ (gram_comp _ _ (gram_comp _ _ (gram_comp W _ hw hra) hwa)
    (reflection_unitary B hb)) hw

omit [DecidableEq ι] in
theorem conjugate_reflection (W : Matrix κ κ ℂ) (A : Matrix κ ι ℂ)
    (hw : Wᴴ * W = 1) :
    W * (-reflection A) * Wᴴ = -reflection (W * A) := by
  have hw' : W * Wᴴ = 1 := mul_eq_one_comm.mp hw
  simp only [reflection, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, hw',
    Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- State immediately before the inverse call. -/
theorem first_reflection (P B : Matrix κ ι ℂ) (M : Matrix ι ι ℂ)
    (hoverlap : Bᴴ * P = (2 : ℂ)⁻¹ • M) :
    reflection B * P = P - B * M := by
  rw [reflection, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
    hoverlap, Matrix.mul_smul, smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-- The second reflection recovers the full output, including its leakage component. -/
theorem double_reflection (P B : Matrix κ ι ℂ) (M : Matrix ι ι ℂ)
    (hp : Pᴴ * P = 1) (hoverlap : Bᴴ * P = (2 : ℂ)⁻¹ • M) :
    (-reflection P) * (reflection B * P) = P * (1 - Mᴴ * M) + B * M := by
  have hpb : Pᴴ * B = (2 : ℂ)⁻¹ • Mᴴ := by
    simpa using congrArg Matrix.conjTranspose hoverlap
  rw [first_reflection P B M hoverlap]
  have hinner : Pᴴ * (P - B * M) = 1 - (2 : ℂ)⁻¹ • (Mᴴ * M) := by
    rw [Matrix.mul_sub, hp, ← Matrix.mul_assoc, hpb, Matrix.smul_mul]
  rw [reflection, Matrix.neg_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_assoc P Pᴴ, hinner]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  module

theorem threeCalls_apply (W : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ) (M : Matrix ι ι ℂ)
    (hw : Wᴴ * W = 1) (ha : Aᴴ * A = 1) (hoverlap : Bᴴ * W * A = (2 : ℂ)⁻¹ • M) :
    threeCalls W A B * A = (W * A) * (1 - Mᴴ * M) + B * M := by
  rw [threeCalls, conjugate_reflection W A hw, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [Matrix.mul_assoc] at hoverlap
  exact double_reflection (W * A) B M (gram_comp W A hw ha) hoverlap

/-- The recovered block, equation `eq:cubic`. -/
theorem threeCalls_block (W : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ) (M : Matrix ι ι ℂ)
    (hw : Wᴴ * W = 1) (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (hoverlap : Bᴴ * W * A = (2 : ℂ)⁻¹ • M) :
    Bᴴ * (threeCalls W A B * A) = cubic M := by
  rw [threeCalls_apply W A B M hw ha hoverlap, Matrix.mul_add, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc Bᴴ B, hb, Matrix.one_mul, ← Matrix.mul_assoc Bᴴ W, hoverlap]
  simp only [cubic, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  module

omit [DecidableEq κ] in
/-- Squared joint error. The linear terms cancel for arbitrary complex, possibly
nonnormal `M`. This cancellation is lost by first taking a block norm. -/
theorem recovery_error_gram (T B : Matrix κ ι ℂ) (M U : Matrix ι ι ℂ)
    (ht : Tᴴ * T = 1) (hb : Bᴴ * B = 1) (hblock : Bᴴ * T = cubic M)
    (hu : Uᴴ * U = 1) :
    (T - B * U)ᴴ * (T - B * U) =
      (M - U)ᴴ * (M - U) + (2 : ℂ)⁻¹ •
        (Uᴴ * (M - U) * (Mᴴ * M - 1) + (Mᴴ * M - 1) * (Uᴴ * (M - U))ᴴ) := by
  have htb : Tᴴ * B = (cubic M)ᴴ := by
    simpa using congrArg Matrix.conjTranspose hblock
  have htbu : Tᴴ * (B * U) = (cubic M)ᴴ * U := by rw [← Matrix.mul_assoc, htb]
  have hbut : (B * U)ᴴ * T = Uᴴ * cubic M := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hblock]
  have hk : Uᴴ * (M - U) = Uᴴ * M - 1 := by rw [Matrix.mul_sub, hu]
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ht,
    htbu, hbut, gram_comp B U hb hu, hk]
  simp only [cubic, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    star_inv₀, star_ofNat, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, hu, Matrix.mul_assoc]
  module

omit [DecidableEq μ] in
/-- Isometries on the left preserve the rectangular L² operator norm. -/
theorem norm_mul_isometry (V : Matrix μ κ ℂ) (A : Matrix κ ι ℂ) (hv : Vᴴ * V = 1) :
    ‖V * A‖ = ‖A‖ := by
  have hs := Matrix.l2_opNorm_conjTranspose_mul_self (V * A)
  rw [gram_left V A A hv, Matrix.l2_opNorm_conjTranspose_mul_self] at hs
  nlinarith [norm_nonneg A, norm_nonneg (V * A)]

theorem gram_defect_le (M U : Matrix ι ι ℂ) (e : ℝ) (hu : Uᴴ * U = 1)
    (he : ‖M - U‖ ≤ e) : ‖Mᴴ * M - 1‖ ≤ 2 * e + e ^ 2 := by
  have he' := (norm_nonneg _).trans he
  have hu' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hu
  have hd : Mᴴ * M - 1 =
      Uᴴ * (M - U) + (Uᴴ * (M - U))ᴴ + (M - U)ᴴ * (M - U) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul, hu]
    abel
  rw [hd]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose, norm_mul_isometry _ _ hu',
    Matrix.l2_opNorm_conjTranspose_mul_self]
  nlinarith [norm_nonneg (M - U)]

omit [DecidableEq κ] in
/-- Stability of a recovered embedding with the specified cubic block. -/
theorem cubic_stability (T B : Matrix κ ι ℂ) (M U : Matrix ι ι ℂ) (e : ℝ)
    (ht : Tᴴ * T = 1) (hb : Bᴴ * B = 1) (hblock : Bᴴ * T = cubic M)
    (hu : Uᴴ * U = 1) (he : ‖M - U‖ ≤ e) :
    ‖T - B * U‖ ≤ e * Real.sqrt (3 + e) := by
  have he' := (norm_nonneg _).trans he
  have hu' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hu
  have hx := gram_defect_le M U e hu he
  have hk : ‖Uᴴ * (M - U)‖ ≤ e := by rw [norm_mul_isometry _ _ hu']; exact he
  have hk' : ‖(Uᴴ * (M - U))ᴴ‖ ≤ e := by rw [Matrix.l2_opNorm_conjTranspose]; exact hk
  have hs : ‖T - B * U‖ ^ 2 ≤ (e * Real.sqrt (3 + e)) ^ 2 := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, recovery_error_gram T B M U ht hb hblock hu,
      mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 3 + e)]
    refine (norm_add_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, norm_smul, norm_inv, Complex.norm_ofNat]
    calc
      _ ≤ e * e + (2 : ℝ)⁻¹ * (e * (2 * e + e ^ 2) + (2 * e + e ^ 2) * e) := by
        refine add_le_add (mul_self_le_mul_self (norm_nonneg _) he)
          (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity))
        · exact (norm_mul_le _ _).trans (mul_le_mul hk hx (norm_nonneg _) he')
        · exact (norm_mul_le _ _).trans (mul_le_mul hx hk' (norm_nonneg _) (by positivity))
      _ = _ := by ring
  exact le_of_sq_le_sq hs (by positivity)

/-- Three-call recovery theorem with separate input and output embeddings. -/
theorem recover (W : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ) (M U : Matrix ι ι ℂ) (e : ℝ)
    (hw : Wᴴ * W = 1) (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (hoverlap : Bᴴ * W * A = (2 : ℂ)⁻¹ • M)
    (hu : Uᴴ * U = 1) (he : ‖M - U‖ ≤ e) :
    ‖threeCalls W A B * A - B * U‖ ≤ e * Real.sqrt (3 + e) :=
  cubic_stability _ B M U e (gram_comp _ _ (threeCalls_unitary W A B hw ha hb) ha)
    hb (threeCalls_block W A B M hw ha hb hoverlap) hu he

/-- At amplitude one half the full-width leaf solver needs no extra label. -/
theorem recover_half (W : Matrix κ κ ℂ) (E : Matrix κ ι ℂ) (M U : Matrix ι ι ℂ) (e : ℝ)
    (hw : Wᴴ * W = 1) (hee : Eᴴ * E = 1) (hb : Eᴴ * W * E = (2 : ℂ)⁻¹ • M)
    (hu : Uᴴ * U = 1) (he : ‖M - U‖ ≤ e) :
    ‖threeCalls W E E * E - E * U‖ ≤ e * Real.sqrt (3 + e) :=
  recover W E E M U e hw hee hee hb hu he

end CoulombDynamics.Partition
