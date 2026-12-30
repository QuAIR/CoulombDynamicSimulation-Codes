module

public import CoulombDynamics.Fermion.Slot

/-!
# Pauli exclusion on labelled records

For any orbital, applying its rank-one projector on two different labels
annihilates an alternating state. Hence the sum of these projectors is itself
idempotent on the antisymmetric sector. We use the unnormalized identities
throughout, so zero-probability conditional states are included.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace CoulombDynamics.Fermion

variable {ι R : Type*}

/-- Ket-bra matrix, with no normalization requirement. -/
def outer (v w : ι → ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => v i * conj (w j)

@[simp] theorem outer_apply (v w : ι → ℂ) (i j : ι) :
    outer v w i j = v i * conj (w j) := rfl

@[simp] theorem outer_adj (v w : ι → ℂ) : (outer v w)ᴴ = outer w v := by
  ext
  simp [mul_comm]

variable [Fintype ι]

theorem outer_mulVec (u v w : ι → ℂ) : outer u v *ᵥ w = pair v w • u := by
  ext
  simp only [Matrix.mulVec, dotProduct, outer_apply, pair, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem outer_mul (u v w z : ι → ℂ) : outer u v * outer w z = pair v w • outer u z := by
  ext
  simp only [Matrix.mul_apply, outer_apply, pair, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq R]

theorem slot_smul_op (i : R) (X : Matrix ι ι ℂ) (c : ℂ) (ψ : (R → ι) → ℂ) :
    slot i (c • X) ψ = c • slot i X ψ := by
  ext
  simp [slot, Finset.mul_sum, mul_assoc]

theorem slot_neg (i : R) (X : Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) :
    slot i X (-ψ) = -slot i X ψ := by
  ext
  simp [slot]

omit [Fintype ι] in
theorem update_swap {i j : R} (hij : i ≠ j) (x : R → ι) (a b : ι) :
    Function.update (Function.update x i a) j b ∘ Equiv.swap i j =
      Function.update (Function.update x i b) j a := by
  ext k
  by_cases hi : k = i
  · simp [hi, hij]
  by_cases hj : k = j
  · simp [hj, hij]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]

omit [Fintype ι] in
theorem update_relabel (i : R) (σ : Equiv.Perm R) (x : R → ι) (a : ι) :
    Function.update x (σ i) a ∘ σ = Function.update (x ∘ σ) i a := by
  ext k
  by_cases h : k = i <;> simp [h]

theorem slot_relabel (i : R) (σ : Equiv.Perm R) (X : Matrix ι ι ℂ)
    (ψ : (R → ι) → ℂ) (x : R → ι) :
    slot i X ψ (x ∘ σ) = slot (σ i) X (fun y => ψ (y ∘ σ)) x := by
  simp only [slot, update_relabel, Function.comp_apply]

theorem Alternating.exclusion {ψ : (R → ι) → ℂ} (h : Alternating ψ)
    {i j : R} (hij : i ≠ j) (v w u : ι → ℂ) :
    slot i (outer v u) (slot j (outer w u) ψ) = 0 := by
  funext x
  have hz : slot i (outer v u) (slot j (outer w u) ψ) x =
      -slot i (outer v u) (slot j (outer w u) ψ) x := by
    simp only [slot, outer_apply, Function.update_of_ne hij.symm, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hp := h i j hij (Function.update (Function.update x i a) j b)
    rw [update_swap hij] at hp
    rw [hp]
    ring
  change _ = (0 : ℂ)
  linear_combination hz / 2

variable [Fintype R]

/-- Covariance under the simultaneous transposition of both amplitudes. -/
theorem Alternating.pair_slot_eq {ψ φ : (R → ι) → ℂ} (h : Alternating ψ) (h' : Alternating φ)
    (X : Matrix ι ι ℂ) (i j : R) :
    pair ψ (slot i X φ) = pair ψ (slot j X φ) := by
  by_cases hij : i = j
  · rw [hij]
  let σ := Equiv.swap i j
  let e : Equiv.Perm (R → ι) := Equiv.arrowCongr σ.symm (Equiv.refl ι)
  have he (x : R → ι) : e x = x ∘ σ := rfl
  have hφ : (fun y => φ (y ∘ σ)) = -φ := funext (h' i j hij)
  have hx : ψ ∘ e = -ψ := funext (h i j hij)
  have hy : slot i X φ ∘ e = -slot j X φ := by
    funext x
    rw [Function.comp_apply, he, slot_relabel, hφ, slot_neg, show σ i = j by simp [σ]]
  rw [← pair_reindex e ψ (slot i X φ), hx, hy, pair_neg_left, pair_neg_right, neg_neg]

theorem Alternating.pair_liftOne_eq {ψ φ : (R → ι) → ℂ} (h : Alternating ψ)
    (h' : Alternating φ) (X : Matrix ι ι ℂ) (i : R) :
    pair ψ (liftOne X φ) = Fintype.card R * pair ψ (slot i X φ) := by
  simp only [liftOne, pair_sum_right]
  simp_rw [fun j => h.pair_slot_eq h' X j i]
  simp

theorem Alternating.liftOne_outer_sq {ψ : (R → ι) → ℂ} (h : Alternating ψ)
    (v : ι → ℂ) :
    liftOne (outer v v) (liftOne (outer v v) ψ) =
      pair v v • liftOne (outer v v) ψ := by
  rw [liftOne, liftOne, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slot_sum, Finset.sum_eq_single i]
  · rw [← slot_mul, outer_mul, slot_smul_op]
  · exact fun j _ hji => h.exclusion (Ne.symm hji) _ _ _
  · simp

/-- The occupation of an arbitrary orbital is bounded by its squared norm. -/
theorem Alternating.pauli {ψ : (R → ι) → ℂ} (h : Alternating ψ) (v : ι → ℂ) :
    (pair ψ (liftOne (outer v v) ψ)).re ≤ (pair v v).re * (pair ψ ψ).re := by
  by_cases hv : v = 0
  · subst v
    simp [liftOne, pair, slot, Finset.sum_apply]
  let y := liftOne (outer v v) ψ
  let r := pair v v
  have hr : 0 < r.re := by
    simp [r, pair_self_re, hv]
  have hc : conj r = r := pair_conj v v
  have hy : pair ψ y = pair y ψ := by
    unfold y
    rw [pair_liftOne, outer_adj]
  have he : pair y y = r * pair ψ y := by
    have ht := pair_liftOne (outer v v) ψ y
    rw [outer_adj] at ht
    change _ = pair y y at ht
    rw [← ht, show liftOne (outer v v) y = r • y from h.liftOne_outer_sq v, pair_smul_right]
  have hp := pair_self_nonneg (r • ψ - y)
  rw [pair_sub_left, pair_sub_right, pair_sub_right, pair_smul_left, pair_smul_left,
    pair_smul_right, pair_smul_right, hc, ← hy, he] at hp
  have hi : r.im = 0 := by
    have hc' := congrArg Complex.im hc
    simp only [Complex.conj_im] at hc'
    linarith
  simp only [Complex.sub_re, Complex.mul_re, hi, zero_mul, sub_zero] at hp
  change (pair ψ y).re ≤ r.re * (pair ψ ψ).re
  apply le_of_mul_le_mul_left _ hr
  linarith

end CoulombDynamics.Fermion
