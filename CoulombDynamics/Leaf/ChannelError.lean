module

public import CoulombDynamics.Leaf.Restriction
public import CoulombDynamics.Workspace.PhaseWord

/-!
# Per-address approximation without dimension factors

The difference channel uses the same forward and reverse addresses.
Changing the amplitudes by at most ε changes the averaged block by at
most ε in operator norm. The threshold and phase errors add.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Workspace

namespace Channel

variable {ι α : Type*} (K : Channel ι α)

def replace (z : ι × α → ℂ)
    (h : ∀ x, z x ≠ 0 → K.backward (K.forward x) = x)
    (hz : ∀ x, ‖z x‖ ≤ 1) : Channel ι α where
  forward := K.forward
  backward := K.backward
  amp := z
  inverse := h
  bound := hz

variable [Fintype ι] [DecidableEq ι] [Fintype α]

theorem error (M : Channel ι α) (hf : M.forward = K.forward) (hg : M.backward = K.backward)
    {ε : ℝ} (he : 0 < ε) (h : ∀ x, ‖M.amp x - K.amp x‖ ≤ ε) :
    ‖M.matrix - K.matrix‖ ≤ ε := by
  classical
  let z (x : ι × α) := (M.amp x - K.amp x) / (ε:ℂ)
  have hz (x : ι × α) : ‖z x‖ ≤ 1 := by
    unfold z
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg he.le]
    exact (div_le_one he).mpr (h x)
  have hi (x : ι × α) (hx : z x ≠ 0) : K.backward (K.forward x) = x := by
    by_cases hk : K.amp x = 0
    · have hm : M.amp x ≠ 0 := by
        intro hm
        exact hx (by simp [z, hm, hk])
      rw [← hf, ← hg]
      exact M.inverse _ hm
    · exact K.inverse _ hk
  let R := K.replace z hi hz
  have hr : M.raw - K.raw = ε • R.raw := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, raw_apply, raw_apply, raw_apply, hf,
      ← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [R, replace, z, Complex.real_smul]
    split
    · rw [mul_div_cancel₀ _ (by exact_mod_cast he.ne')]
    · simp
  rw [matrix, matrix, ← smul_sub, hr, smul_comm, ← matrix, norm_smul, Real.norm_of_nonneg he.le]
  exact mul_le_of_le_one_right he.le R.norm_le

end Channel

theorem cis_sub (x y : ℝ) : ‖cis x - cis y‖ ≤ |x-y| := by
  rw [cis, cis, mul_comm (x:ℂ), mul_comm (y:ℂ)]
  exact expImaginary_sub x y

theorem polar_error {x y θ φ δ η : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hmag : |y-x| ≤ δ) (hphase : |φ-θ| ≤ η) :
    ‖(y:ℂ) * cis φ - (x:ℂ) * cis θ‖ ≤ δ + η := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((x:ℂ) * cis φ) _).trans
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_cis, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hx]
  exact add_le_add hmag ((mul_le_of_le_one_left (norm_nonneg _) hx').trans
    ((cis_sub _ _).trans hphase))

theorem cut_phase_error {r : ℕ} (hr : 0 < r) {x θ φ η : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hphase : |φ-θ| ≤ η) :
    ‖(((Grid.cut r x : ℝ) / r : ℝ) : ℂ) * cis φ - (x:ℂ) * cis θ‖ ≤ 1/(r:ℝ) + η :=
  polar_error hx hx' (Grid.cut_error hr hx) hphase

end CoulombDynamics.Leaf
