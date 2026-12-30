module

public import CoulombDynamics.Execution.Marginal
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Spectral measurements of a subsystem

Diagonalizing a local observable provides a probability distribution for
each state. The signs of the differences of these probabilities define a
single unitary test attaining their full absolute difference.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Matrix Fermion Execution
open scoped Classical ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def spectral (U : Matrix ι ι ℂ) (v : ι → ℝ) : Matrix ι ι ℂ :=
  U * diagonal (fun i => (v i : ℂ)) * Uᴴ

theorem spectral_form {X : Matrix ι ι ℂ} (h : X.IsHermitian) :
    X = spectral h.eigenvectorUnitary h.eigenvalues := h.spectral_theorem

theorem spectral_sq {U : Matrix ι ι ℂ} (hu : U ∈ unitaryGroup _ ℂ) (v : ι → ℝ) :
    spectral U v * spectral U v = spectral U (fun i => v i ^ 2) := by
  let D := diagonal (fun i => (v i : ℂ))
  have h : Uᴴ * U = 1 := hu.1
  change U * D * Uᴴ * (U * D * Uᴴ) = _
  rw [← mul_assoc, ← mul_assoc, mul_assoc (U * D) Uᴴ U, h, mul_one, mul_assoc U D D]
  simp [D, spectral, diagonal_mul_diagonal, sq]

theorem spectral_unitary {U : Matrix ι ι ℂ} (hu : U ∈ unitaryGroup _ ℂ)
    (v : ι → ℝ) (hv : ∀ i, v i ^ 2 = 1) : spectral U v ∈ unitaryGroup _ ℂ := by
  have hh : (spectral U v)ᴴ = spectral U v := by
    have hh' : star (fun i => (v i : ℂ)) = fun i => (v i : ℂ) := by
      funext i
      simp
    simp [spectral, mul_assoc, hh']
  rw [mem_unitaryGroup_iff]
  change spectral U v * (spectral U v)ᴴ = 1
  rw [hh, spectral_sq hu]
  simp only [hv, spectral, Complex.ofReal_one]
  rw [diagonal_one, mul_one]
  exact hu.2

theorem spectral_pair (U : Matrix ι ι ℂ) (v : ι → ℝ) (ψ : ι → ℂ) :
    (pair ψ (spectral U v *ᵥ ψ)).re = ∑ i, v i * ‖(Uᴴ *ᵥ ψ) i‖ ^ 2 := by
  rw [spectral, ← mulVec_mulVec, ← mulVec_mulVec, pair_mulVec_adj]
  simp only [pair, mulVec_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.conj_mul']
  simp [← Complex.ofReal_pow]

variable {D W : Type} [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]

def probabilities (e : D ↪ W) (U : Operator D) (ψ : Bits W → ℂ) (i : Bits D) : ℝ :=
  ∑ z, ‖(Uᴴ *ᵥ fiber e ψ z) i‖ ^ 2

theorem probabilities_nonneg (e : D ↪ W) (U : Operator D) (ψ : Bits W → ℂ) (i : Bits D) :
    0 ≤ probabilities e U ψ i := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem probabilities_sum (e : D ↪ W) {U : Operator D} (hu : U ∈ unitaryGroup _ ℂ)
    (ψ : Bits W → ℂ) : ∑ i, probabilities e U ψ i = mass ψ := by
  have hu' : Uᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change Uᴴ * Uᴴᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact hu.1
  simp only [probabilities]
  rw [Finset.sum_comm, mass, pair_fibers e, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mass_norm_sum, mass_unitary hu']
  rfl

theorem probabilities_test (e : D ↪ W) (U : Operator D) (v : Bits D → ℝ) (ψ : Bits W → ℂ) :
    (pair ψ (place e (spectral U v) *ᵥ ψ)).re = ∑ i, v i * probabilities e U ψ i := by
  rw [pair_fibers e, Complex.re_sum]
  simp only [probabilities, fiber_action, spectral_pair, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem probabilities_square (e : D ↪ W) {A : Operator D} (ha : A.IsHermitian)
    (ψ : Bits W → ℂ) :
    mass (place e A *ᵥ ψ) =
      ∑ i, ha.eigenvalues i ^ 2 * probabilities e ha.eigenvectorUnitary ψ i := by
  have he : A * A = spectral ha.eigenvectorUnitary (fun i => ha.eigenvalues i ^ 2) :=
    (congrArg (fun X => X * X) (spectral_form ha)).trans
      (spectral_sq ha.eigenvectorUnitary.property _)
  have hh : (place e A)ᴴ = place e A := by rw [place_star, ha.eq]
  rw [mass, pair_mulVec_adj, hh, mulVec_mulVec, ← place_mul, he, ← probabilities_test]
  rw [← pair_conj, Complex.conj_re]

def signChoice (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem signChoice_sq (x : ℝ) : signChoice x ^ 2 = 1 := by
  unfold signChoice
  split <;> norm_num

theorem signChoice_mul (x : ℝ) : signChoice x * x = |x| := by
  unfold signChoice
  split
  · rw [neg_one_mul, abs_of_neg ‹_›]
  · rw [one_mul, abs_of_nonneg (le_of_not_gt ‹_›)]

theorem probabilities_l1 (e : D ↪ W) {U : Operator D} (hu : U ∈ unitaryGroup _ ℂ)
    (ψ φ : Bits W → ℂ) (δ : ℝ)
    (h : ∀ B : Operator D, B ∈ unitaryGroup _ ℂ →
      (pair ψ (place e B *ᵥ ψ) - pair φ (place e B *ᵥ φ)).re ≤ δ) :
    ∑ i, |probabilities e U ψ i - probabilities e U φ i| ≤ δ := by
  let v (i : Bits D) := signChoice (probabilities e U ψ i - probabilities e U φ i)
  have ht := h _ (spectral_unitary hu v (fun _ => signChoice_sq _))
  rw [Complex.sub_re, probabilities_test, probabilities_test, ← Finset.sum_sub_distrib] at ht
  simpa only [← mul_sub, v, signChoice_mul] using ht

end CoulombDynamics.Returns
