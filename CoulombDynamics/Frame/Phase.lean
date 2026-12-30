module

public import CoulombDynamics.Frame.Scale

/-!
# Interaction-picture phases on local matrix entries

The free conjugation depends on a single signed energy gap. In
particular the operator can be evaluated without reading any spectator
energies. This is true for the rounded table as well as the physical one.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open scoped ComplexConjugate

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The phase of a gap in normalized time. -/
def gapPhase (d t x : ℝ) := Complex.exp (Complex.I * ((d⁻¹ * t : ℝ) : ℂ) * x)

theorem gapPhase_norm (d t x : ℝ) : ‖gapPhase d t x‖ = 1 := by
  rw [gapPhase, Complex.norm_exp]
  simp

theorem evolve_kinetic (E : ι → ℝ) (t : ℝ) :
    evolve (kinetic E) t =
      diagonal (fun i => Complex.exp (-(Complex.I * (t : ℂ)) * E i)) := by
  rw [evolve_eq, kinetic, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rfl

theorem transport_kinetic_apply (E : ι → ℝ) (X : Matrix ι ι ℂ) (d t : ℝ) (i j : ι) :
    transport (evolve (kinetic E) (d⁻¹ * t)) X i j =
      gapPhase d t (E i - E j) * X i j := by
  rw [transport, evolve_kinetic, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, neg_mul, neg_neg, gapPhase, Complex.ofReal_sub]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2
  ring

theorem normalized_kinetic_apply (E : ι → ℝ) (X : Matrix ι ι ℂ) (d t : ℝ) (i j : ι) :
    normalized (kinetic E) X d t i j =
      (d⁻¹ : ℝ) • ((-Complex.I) * (gapPhase d t (E i - E j) * X i j)) := by
  rw [normalized, Matrix.smul_apply, Matrix.smul_apply, transport_kinetic_apply, smul_eq_mul]

theorem EntryBound.normalized {a : ℝ} {X : Matrix ι ι ℂ} (h : EntryBound X a)
    (E : ι → ℝ) {d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    EntryBound (Frame.normalized (kinetic E) X d t) (d⁻¹ * a) := by
  apply h.scale (by positivity)
  intro i j
  rw [normalized_kinetic_apply]
  simp [gapPhase_norm, abs_of_nonneg hd]

theorem normalized_sum {α : Type*} (s : Finset α) (B : α → Matrix ι ι ℂ)
    (A : Matrix ι ι ℂ) (d t : ℝ) :
    normalized A (∑ j ∈ s, B j) d t = ∑ j ∈ s, normalized A (B j) d t := by
  simp only [normalized, transport_sum, Finset.smul_sum]

@[simp] theorem normalized_zero (A : Matrix ι ι ℂ) (d t : ℝ) : normalized A 0 d t = 0 := by
  simp [normalized, transport]

open CoulombDynamics.Model

variable {n m g : ℕ} {σ : Type*}

theorem normalized_supported {s : Finset (Label n σ)} {X : Op n m g}
    (h : Supported (site σ) s X) (κ d t : ℝ) :
    Supported (site σ) s (normalized (kinetic (energy κ)) X d t) where
  spectator {x y} hz := h.spectator (show X x y ≠ 0 from fun he => hz
    (by simp [normalized_kinetic_apply, he]))
  invariant π hπ x y := by
    by_cases hx : X x y = 0
    · simp [normalized_kinetic_apply, h.invariant π hπ, hx]
    · rw [normalized_kinetic_apply, normalized_kinetic_apply, h.invariant π hπ,
        h.gap (energy κ) (fun _ v => κ * Model.sq (idx v.1)) (energy_additive κ) π hπ x y hx]

end CoulombDynamics.Frame
