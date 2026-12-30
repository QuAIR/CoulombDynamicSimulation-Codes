module

public import CoulombDynamics.Partition.Ordered
public import CoulombDynamics.Partition.Labels
public import CoulombDynamics.Partition.Interpolation

/-!
# Linear means and the final unitary

A finite mean is a continuous linear map, so it may be used directly by
`observed_bound`. Stacking the matrix-valued random variables in orthogonal
rows proves the operator Cauchy--Schwarz bound without a dimension factor.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Matrix
open scoped Matrix.Norms.L2Operator Classical BigOperators

section Mean

variable {Ω H : Type*} [Fintype Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Normalized counting measure as a continuous linear map. -/
def mean (Ω H : Type*) [Fintype Ω] [NormedAddCommGroup H] [NormedSpace ℝ H] :
    (Ω → H) →L[ℝ] H :=
  (Fintype.card Ω : ℝ)⁻¹ • ∑ w, ContinuousLinearMap.proj w

theorem mean_apply (f : Ω → H) : mean Ω H f = (Fintype.card Ω : ℝ)⁻¹ • ∑ w, f w := by
  simp [mean, _root_.sum_apply]

theorem mean_const [Nonempty Ω] (A : H) : mean Ω H (fun _ => A) = A := by
  rw [mean_apply, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

theorem mean_smul (f : Ω → ℝ) (A : H) :
    mean Ω H (fun w => f w • A) = (𝔼 w, f w) • A := by
  rw [mean_apply, ← sum_smul, smul_smul, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

theorem mean_sum {I : Type*} (s : Finset I) (f : I → Ω → H) :
    mean Ω H (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, mean Ω H (f i) := by
  rw [show (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, f i by ext; simp, map_sum]

theorem norm_mean_le (f : Ω → H) :
    ‖mean Ω H f‖ ≤ (𝔼 w, ‖f w‖) := by
  rw [mean_apply, norm_smul, Real.norm_of_nonneg (by positivity),
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)

/-- Palette and its seed, allowing a different seed type for each palette. -/
abbrev Samples (K : ℕ) (Y : ℕ → Type*) := Σ j : Fin K, Y j.val

/-- Signed linear combination of the seed means. -/
def extrapolate (B A K : ℕ) (Y : ℕ → Type*) [∀ j, Fintype (Y j)]
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    (Samples K Y → H) →L[ℝ] H :=
  ∑ j : Fin K, weight B A K j.val • ((mean (Y j.val) H).comp
    (ContinuousLinearMap.pi fun w => ContinuousLinearMap.proj ⟨j, w⟩))

theorem extrapolate_apply (B A K : ℕ) (Y : ℕ → Type*) [∀ j, Fintype (Y j)]
    (f : Samples K Y → H) :
    extrapolate B A K Y H f =
      ∑ j : Fin K, weight B A K j.val • mean (Y j.val) H (fun w => f ⟨j, w⟩) := by
  simp [extrapolate, _root_.sum_apply]

theorem extrapolate_range (B A K : ℕ) (Y : ℕ → Type*) [∀ j, Fintype (Y j)]
    (f : ∀ j, Y j → H) :
    extrapolate B A K Y H (fun p => f p.1.val p.2) =
      ∑ j ∈ range K, weight B A K j • mean (Y j) H (f j) := by
  rw [extrapolate_apply]
  exact Fin.sum_univ_eq_sum_range (fun j => weight B A K j • mean (Y j) H (f j)) K

theorem extrapolate_const {B A K : ℕ} (hb : 2 ≤ B) (ha : 2 ≤ A) (hk : 0 < K)
    (Y : ℕ → Type*) [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] (U : H) :
    extrapolate B A K Y H (fun _ => U) = U := by
  rw [extrapolate_range B A K Y (fun _ _ => U)]
  simp_rw [mean_const]
  rw [← sum_smul, weight_sum hb ha hk, one_smul]

end Mean

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]

/-- Matrix with the normalized samples as block rows. -/
def sampleRows (F : Ω → Matrix ι ι ℂ) : Matrix (ι × Ω) ι ℂ :=
  stack fun w => Real.sqrt (Fintype.card Ω : ℝ)⁻¹ • F w

theorem sampleRows_gram (F G : Ω → Matrix ι ι ℂ) :
    (sampleRows F)ᴴ * sampleRows G = mean Ω _ (fun w => (F w)ᴴ * G w) := by
  rw [sampleRows, sampleRows, stack_gram, mean_apply, Finset.smul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt (by positivity)]

/-- The random unitary drops out before expanding the squared product. -/
theorem mean_mul_unitary [Nonempty Ω] (P U : Ω → Matrix ι ι ℂ)
    (hU : ∀ w, U w ∈ Matrix.unitaryGroup ι ℂ) :
    ‖mean Ω _ (fun w => P w * U w)‖ ≤
      Real.sqrt ‖mean Ω _ (fun w => P w * (P w)ᴴ)‖ := by
  classical
  let A := fun w => (P w)ᴴ
  have hp : (sampleRows A)ᴴ * sampleRows U = mean Ω _ (fun w => P w * U w) := by
    simp [sampleRows_gram, A]
  have hpp : (sampleRows A)ᴴ * sampleRows A = mean Ω _ (fun w => P w * (P w)ᴴ) := by
    simp [sampleRows_gram, A]
  have hu : (sampleRows U)ᴴ * sampleRows U = 1 := by
    have he (w : Ω) : (U w)ᴴ * U w = 1 := (hU w).1
    rw [sampleRows_gram]
    simp_rw [he]
    exact mean_const _
  have hn : ‖sampleRows U‖ ≤ 1 := by
    have hs := Matrix.l2_opNorm_conjTranspose_mul_self (sampleRows U)
    rw [hu] at hs
    have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 :=
      Frame.unitary_norm_le (one_mem (Matrix.unitaryGroup ι ℂ))
    nlinarith
  rw [← hp, ← hpp, Matrix.l2_opNorm_conjTranspose_mul_self, ← sq, Real.sqrt_sq (norm_nonneg _)]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_of_le_one_right (norm_nonneg _) hn

theorem ordered_apply (F : ℝ → Ω → Matrix ι ι ℂ) {k : ℕ} (t : Fin k → ℝ) (w : Ω) :
    ordered F t w = ordered (fun s => F s w) t := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ordered, Pi.mul_apply, ih]

end CoulombDynamics.Partition.ColorWord
