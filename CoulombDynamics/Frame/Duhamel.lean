module

public import Mathlib

/-!
# Stability of finite-dimensional propagation

All estimates use the induced Euclidean operator norm. In particular the
Lipschitz constant for the exponential on skew-adjoint matrices is one, with
no dimension factor and no exponential loss in the kinetic energy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exponentiation of a skew-adjoint generator for real parameter `s`. -/
def flow (A : Matrix ι ι ℂ) (s : ℝ) := NormedSpace.exp (s • A)

@[simp] theorem flow_zero (A : Matrix ι ι ℂ) : flow A 0 = 1 := by
  simp [flow]

@[simp] theorem flow_one (A : Matrix ι ι ℂ) : flow A 1 = NormedSpace.exp A := by
  simp [flow]

theorem flow_deriv (A : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (flow A) (flow A s * A) s :=
  hasDerivAt_exp_smul_const A s

theorem flow_deriv' (A : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (flow A) (A * flow A s) s :=
  hasDerivAt_exp_smul_const' A s

theorem flow_continuous (A : Matrix ι ι ℂ) : Continuous (flow A) :=
  continuous_iff_continuousAt.mpr fun s => (flow_deriv A s).continuousAt

theorem flow_add (A : Matrix ι ι ℂ) (s t : ℝ) :
    flow A (s + t) = flow A s * flow A t := by
  unfold flow
  rw [add_smul]
  exact exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _)

theorem flow_adjoint {A : Matrix ι ι ℂ} (hA : Aᴴ = -A) (s : ℝ) :
    (flow A s)ᴴ = flow A (-s) := by
  rw [flow, flow, ← exp_conjTranspose, conjTranspose_smul, hA]
  simp

theorem flow_unitary {A : Matrix ι ι ℂ} (hA : Aᴴ = -A) (s : ℝ) :
    flow A s ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff]
  change flow A s * (flow A s)ᴴ = 1
  rw [flow_adjoint hA, ← flow_add, add_neg_cancel, flow_zero]

/-- Differentiate a product that interpolates the two exponentials. -/
theorem duhamel_deriv (A B : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun r => flow A (1 - r) * flow B r)
      (flow A (1 - s) * (B - A) * flow B s) s := by
  have h : HasDerivAt (fun r : ℝ => 1 - r) (-1) s :=
    (hasDerivAt_id s).const_sub 1
  have h₁ : HasDerivAt (fun r : ℝ => flow A (1 - r)) (-(flow A (1 - s) * A)) s := by
    simpa using! (flow_deriv A (1 - s)).scomp s h
  convert h₁.mul (flow_deriv' B s) using 1
  simp only [mul_sub, sub_mul, neg_mul, mul_assoc]
  abel

theorem duhamel_identity (A B : Matrix ι ι ℂ) :
    NormedSpace.exp B - NormedSpace.exp A =
      ∫ s : ℝ in (0 : ℝ)..1, flow A (1 - s) * (B - A) * flow B s := by
  have hc : Continuous (fun s : ℝ => flow A (1 - s) * (B - A) * flow B s) :=
    (((flow_continuous A).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (flow_continuous B)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => duhamel_deriv A B s) (hc.intervalIntegrable 0 1)]
  simp

/-- Duhamel's estimate for skew-adjoint matrices, without commutation assumptions. -/
theorem exp_lipschitz {A B : Matrix ι ι ℂ} (hA : Aᴴ = -A) (hB : Bᴴ = -B) :
    ‖NormedSpace.exp B - NormedSpace.exp A‖ ≤ ‖B - A‖ := by
  rw [duhamel_identity]
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
  simp_rw [CStarRing.norm_mul_mem_unitary _ (flow_unitary hB _),
    CStarRing.norm_mem_unitary_mul _ (flow_unitary hA _)]
  simp

/-- The physical propagator. This formula agrees with
`QuantumAlg.timeEvolutionOp` on a register index type. -/
def evolve (H : Matrix ι ι ℂ) (t : ℝ) := flow ((-Complex.I) • H) t

theorem evolve_eq (H : Matrix ι ι ℂ) (t : ℝ) :
    evolve H t = NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) := by
  unfold evolve flow
  congr 1
  ext i j
  simp
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem skew_generator {H : Matrix ι ι ℂ} (hH : Hᴴ = H) :
    ((-Complex.I) • H)ᴴ = -((-Complex.I) • H) := by
  simp [hH]

theorem evolve_unitary {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (t : ℝ) :
    evolve H t ∈ unitaryGroup ι ℂ :=
  flow_unitary (skew_generator hH) t

theorem evolve_lipschitz {H A : Matrix ι ι ℂ} (hH : Hᴴ = H) (hA : Aᴴ = A)
    (t s : ℝ) : ‖evolve H t - evolve A s‖ ≤ ‖t • H - s • A‖ := by
  have h {X : Matrix ι ι ℂ} (hx : Xᴴ = X) (r : ℝ) :
      (r • ((-Complex.I) • X))ᴴ = -(r • ((-Complex.I) • X)) := by
    rw [conjTranspose_smul, skew_generator hx]
    simp
  apply (exp_lipschitz (h hA s) (h hH t)).trans
  rw [smul_comm t, smul_comm s, ← smul_sub, norm_smul]
  simp

/-- Compare the exact and rounded systems before doing any threshold tests. -/
theorem rounded_error {H A : Matrix ι ι ℂ} (hH : Hᴴ = H) (hA : Aᴴ = A)
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    ‖evolve H t - evolve A s‖ ≤ t * ‖H - A‖ + |t - s| * ‖A‖ := by
  apply (evolve_lipschitz hH hA t s).trans
  rw [show t • H - s • A = t • (H - A) + (t - s) • A by
    rw [smul_sub, sub_smul]; abel]
  exact (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht])

/-- When the full generator is small enough the identity is a valid circuit. -/
theorem identity_error {H : Matrix ι ι ℂ} (hH : Hᴴ = H) {t : ℝ} (ht : 0 ≤ t) :
    ‖evolve H t - 1‖ ≤ t * ‖H‖ := by
  simpa [evolve, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] using
    evolve_lipschitz hH hH t 0

end CoulombDynamics.Frame
