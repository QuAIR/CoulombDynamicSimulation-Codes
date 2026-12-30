module

public import CoulombDynamics.Partition.Labels
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Activation bounds and clean recovery

All comparisons use the positive semidefinite order. The proof of the activation
bounds uses two completions of squares and works also when the defect is large.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
theorem scale_mono {A B : Matrix ι ι ℂ} {r : ℝ} (hr : 0 ≤ r) (h : A ≤ B) :
    (r : ℂ) • A ≤ (r : ℂ) • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul (by simpa using hr : 0 ≤ (r : ℂ))

omit [Fintype ι] in
theorem identity_mono {r s : ℝ} (h : r ≤ s) :
    (r : ℂ) • (1 : Matrix ι ι ℂ) ≤ (s : ℂ) • 1 := by
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (by simpa using h : (r : ℂ) ≤ (s : ℂ)))

theorem hermitian_le_identity (A : Matrix ι ι ℂ) (r : ℝ) (ha : Aᴴ = A) (hr : ‖A‖ ≤ r) :
    A ≤ (r : ℂ) • 1 := by
  refine le_trans ?_ (identity_mono hr)
  simpa [Algebra.algebraMap_eq_smul_one] using IsSelfAdjoint.le_algebraMap_norm_self A ha

theorem positive_norm_le (A : Matrix ι ι ℂ) (r : ℝ) (hr : 0 ≤ r)
    (ha : 0 ≤ A) (h : A ≤ (r : ℂ) • 1) : ‖A‖ ≤ r := by
  rw [CStarAlgebra.norm_le_iff_le_algebraMap A hr ha]
  simpa [Algebra.algebraMap_eq_smul_one] using h

omit [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem sandwich_mono (V : Matrix κ ι ℂ) {A B : Matrix κ κ ℂ} (h : A ≤ B) :
    Vᴴ * A * V ≤ Vᴴ * B * V := by
  rw [Matrix.le_iff] at h ⊢
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using h.conjTranspose_mul_mul_same V

omit [Fintype ι] in
theorem sandwich_identity_le (V : Matrix κ ι ℂ) (hv : Vᴴ * V = 1)
    {A : Matrix κ κ ℂ} {r : ℝ} (h : A ≤ (r : ℂ) • 1) :
    Vᴴ * A * V ≤ (r : ℂ) • 1 := by
  simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hv] using sandwich_mono V h

omit [Fintype ι] [DecidableEq ι] in
theorem projection_bounds (P : Matrix κ κ ℂ) (hp : Pᴴ = P) (hp' : P * P = P) :
    0 ≤ P ∧ P ≤ 1 := by
  constructor
  · simpa only [hp, hp'] using (Matrix.posSemidef_conjTranspose_mul_self P).nonneg
  · rw [Matrix.le_iff]
    have h := Matrix.posSemidef_conjTranspose_mul_self ((1 : Matrix κ κ ℂ) - P)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp', sub_self, sub_zero] at h
    exact h

omit [Fintype ι] in
theorem effect_bounds (P : Matrix κ κ ℂ) (V : Matrix κ ι ℂ)
    (hp : Pᴴ = P) (hp' : P * P = P) (hv : Vᴴ * V = 1) :
    0 ≤ effect P V ∧ effect P V ≤ 1 := by
  obtain ⟨h, h'⟩ := projection_bounds P hp hp'
  exact ⟨by simpa [effect] using sandwich_mono V h, by simpa [effect, hv] using sandwich_mono V h'⟩

/-- Only a deficit of `Mᴴ M` increases the activation probability. -/
theorem gram_shortfall (M U : Matrix ι ι ℂ) (e : ℝ)
    (hu : Uᴴ * U = 1) (he : ‖M - U‖ ≤ e) :
    1 - Mᴴ * M ≤ ((2 * e : ℝ) : ℂ) • 1 := by
  let K := Uᴴ * (M - U)
  have hu' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hu
  have hk : ‖K‖ ≤ e := by
    unfold K
    rw [norm_mul_isometry _ _ hu']
    exact he
  have hdiff : 1 - Mᴴ * M = -(K + Kᴴ) - (M - U)ᴴ * (M - U) := by
    simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul, hu]
    abel
  rw [hdiff]
  refine (sub_le_self _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg).trans
    (hermitian_le_identity _ _ ?_ ?_)
  · simp [add_comm]
  · rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose, two_mul]
    exact add_le_add hk hk

theorem gram_correction_le (M : Matrix ι ι ℂ) :
    Mᴴ * M * (1 - Mᴴ * M) ≤ 1 - Mᴴ * M := by
  have hid : Mᴴ * M * (1 - Mᴴ * M) =
      1 - Mᴴ * M - (1 - Mᴴ * M)ᴴ * (1 - Mᴴ * M) := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul]
    abel
  rw [hid]
  exact sub_le_self _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg

omit [Fintype ι] in
theorem excess_le (A : Matrix ι ι ℂ) (p r e : ℝ) (hp : 1 / 2 ≤ p) (hp' : p ≤ 1)
    (he : 0 ≤ e) (h : A ≤ ((2 * e : ℝ) : ℂ) • 1) :
    (r : ℂ) • 1 + (1 - (p : ℂ)) • A ≤ ((r + e : ℝ) : ℂ) • 1 := by
  have ha := scale_mono (sub_nonneg.mpr hp') h
  have hb : (1 - p) * (2 * e) ≤ e := by nlinarith
  rw [smul_smul, ← Complex.ofReal_mul] at ha
  have hc := ha.trans (identity_mono hb)
  rw [Complex.ofReal_sub, Complex.ofReal_one] at hc
  rw [Complex.ofReal_add, add_smul]
  exact add_le_add_right hc _

/-- Both nonconstant activation effects obey the same additive error budget. -/
theorem effects_le (M U : Matrix ι ι ℂ) (p e : ℝ)
    (hp : 1 / 2 ≤ p) (hp' : p ≤ 1) (hu : Uᴴ * U = 1) (he : ‖M - U‖ ≤ e) :
    (p : ℂ) • 1 - (1 - (p : ℂ)) • (Mᴴ * M) ≤ ((2 * p - 1 + e : ℝ) : ℂ) • 1 ∧
    (p : ℂ) • 1 + (1 - (p : ℂ)) • (Mᴴ * M * (1 - Mᴴ * M)) ≤ ((p + e : ℝ) : ℂ) • 1 := by
  have he0 := (norm_nonneg _).trans he
  have hs := gram_shortfall M U e hu he
  constructor
  · have hid : (p : ℂ) • (1 : Matrix ι ι ℂ) - (1 - (p : ℂ)) • (Mᴴ * M) =
        ((2 * p - 1 : ℝ) : ℂ) • 1 + (1 - (p : ℂ)) • (1 - Mᴴ * M) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
      module
    rw [hid]
    exact excess_le _ _ _ _ hp hp' he0 hs
  · exact excess_le _ _ _ _ hp hp' he0 ((gram_correction_le M).trans hs)

/-- Lemma 5 with a concrete controlled unitary and two distinct idle labels.
The joint error has the same constant as in the full-width specialization. -/
theorem clean_recovery (W : Matrix κ κ ℂ) (E : Matrix κ ι ℂ) (M U : Matrix ι ι ℂ)
    (a e : ℝ) (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (hw : Wᴴ * W = 1) (he : Eᴴ * E = 1)
    (hblock : Eᴴ * W * E = (a : ℂ) • M) (hu : Uᴴ * U = 1) (herr : ‖M - U‖ ≤ e) :
    let A := tagged E (forwardShare a) 1
    let B := tagged E (forwardShare a) 2
    let V := controlled W
    ‖threeCalls V A B * A - B * U‖ ≤ e * Real.sqrt (3 + e) ∧
    effect (active κ) A ≤ ((forwardShare a + e : ℝ) : ℂ) • 1 ∧
    effect (active κ) (beforeInverse V A B) ≤ ((inverseShare a + e : ℝ) : ℂ) • 1 ∧
    effect (active κ) (beforeLast V A B) ≤ ((forwardShare a + e : ℝ) : ℂ) • 1 := by
  obtain ⟨hp, hp'⟩ := forwardShare_bounds a ha ha'
  have hp0 : 0 ≤ forwardShare a := by linarith
  have ha1 := tagged_gram E _ 1 he hp0 hp' (by decide)
  have ha2 := tagged_gram E _ 2 he hp0 hp' (by decide)
  have h1 := tagged_active E _ 1 he hp0 hp' (by decide)
  have h2 := tagged_active E _ 2 he hp0 hp' (by decide)
  obtain ⟨ho, hoc⟩ := tagged_overlap W E M a ha ha' hblock
  have hv := controlled_unitary W hw
  have hvp := controlled_preserves_active W hw
  obtain ⟨hi, hl⟩ := effects_le M U _ _ hp hp' hu herr
  dsimp only
  refine ⟨recover _ _ _ M U _ hv ha1 ha2 ho hu herr, ?_, ?_, ?_⟩
  · rw [h1]
    exact identity_mono (le_add_of_nonneg_right ((norm_nonneg _).trans herr))
  · rw [inverse_effect _ _ _ _ M _ active_adjoint hvp h1 h2 ho hoc, inverseShare_eq a ha]
    exact hi
  · rw [last_effect _ _ _ _ M _ active_adjoint hvp hv ha1 h1 h2 ho hoc]
    exact hl

end CoulombDynamics.Partition
