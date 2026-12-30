module

public import CoulombDynamics.Fermion.Exclusion

/-!
# Finite Hilbert–Schmidt geometry

We keep the matrix norm notation available for the operator norm. The
Hilbert–Schmidt pairing is evaluated by contraction of columns.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace CoulombDynamics.Fermion

variable {ι κ R : Type*} [Fintype ι]

theorem pair_real (f : ι → ℂ) : pair f f = ((pair f f).re : ℂ) := by
  rw [pair_self_re, pair_self, Complex.ofReal_pow]

theorem pair_cauchy (f g : ι → ℂ) : ‖pair f g‖ ^ 2 ≤ (pair f f).re * (pair g g).re := by
  rw [pair_self_re, pair_self_re, ← mul_pow, pair_euclidean]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

theorem pair_mulVec_adj (X : Matrix ι ι ℂ) (f g : ι → ℂ) :
    pair f (X *ᵥ g) = pair (Xᴴ *ᵥ f) g := by
  simp only [pair, mulVec, dotProduct, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [mul_comm, mul_assoc, mul_left_comm]

/-- Hilbert–Schmidt inner product. -/
def hs (X Y : Matrix ι ι ℂ) : ℂ := ∑ j, pair (X.col j) (Y.col j)

/-- Squared Hilbert–Schmidt norm. -/
def hsSq (X : Matrix ι ι ℂ) : ℝ := (hs X X).re

theorem hs_pair (X Y : Matrix ι ι ℂ) :
    hs X Y = pair (fun p : ι × ι => X p.2 p.1) (fun p => Y p.2 p.1) := by
  simp [hs, pair, Fintype.sum_prod_type]

theorem hs_conj (X Y : Matrix ι ι ℂ) : conj (hs X Y) = hs Y X := by
  rw [hs_pair, pair_conj, hs_pair]

theorem hsSq_nonneg (X : Matrix ι ι ℂ) : 0 ≤ hsSq X := by
  rw [hsSq, hs_pair]
  exact pair_self_nonneg _

theorem hsSq_cols (X : Matrix ι ι ℂ) : hsSq X = ∑ j, (pair (X.col j) (X.col j)).re := by
  simp [hsSq, hs]

theorem hs_cauchy (X Y : Matrix ι ι ℂ) : ‖hs X Y‖ ^ 2 ≤ hsSq X * hsSq Y := by
  simp only [hsSq, hs_pair]
  exact pair_cauchy _ _

theorem hs_sub_left (X Y Z : Matrix ι ι ℂ) : hs (X - Y) Z = hs X Z - hs Y Z := by
  simp [hs, Matrix.col, pair, sub_mul, Finset.sum_sub_distrib]

theorem hs_sub_right (X Y Z : Matrix ι ι ℂ) : hs X (Y - Z) = hs X Y - hs X Z := by
  simp [hs, Matrix.col, pair, mul_sub, Finset.sum_sub_distrib]

theorem hs_smul_left (c : ℂ) (X Y : Matrix ι ι ℂ) :
    hs (c • X) Y = conj c * hs X Y := by
  simp [hs, Matrix.col, pair, Finset.mul_sum, mul_assoc]

theorem hs_smul_right (c : ℂ) (X Y : Matrix ι ι ℂ) :
    hs X (c • Y) = c * hs X Y := by
  simp [hs, Matrix.col, pair, Finset.mul_sum, mul_left_comm]

theorem hs_sum_left (s : Finset κ) (X : κ → Matrix ι ι ℂ) (Y : Matrix ι ι ℂ) :
    hs (∑ i ∈ s, X i) Y = ∑ i ∈ s, hs (X i) Y := by
  simp only [hs_pair, Matrix.sum_apply, pair, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem hs_sum_right (s : Finset κ) (X : Matrix ι ι ℂ) (Y : κ → Matrix ι ι ℂ) :
    hs X (∑ i ∈ s, Y i) = ∑ i ∈ s, hs X (Y i) := by
  simp only [hs_pair, Matrix.sum_apply, pair, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem hs_outer (u v : ι → ℂ) (X : Matrix ι ι ℂ) :
    hs (outer u v) X = pair u (X *ᵥ v) := by
  simp only [hs, pair, Matrix.col_apply, outer_apply, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem hs_outer_right (u v : ι → ℂ) (X : Matrix ι ι ℂ) :
    hs X (outer u v) = pair v (Xᴴ *ᵥ u) := by
  rw [← hs_conj, hs_outer, pair_mulVec_adj X u v, pair_conj]

theorem hsSq_sub_smul (X P : Matrix ι ι ℂ) (r : ℝ) :
    hsSq (X - (r : ℂ) • P) = hsSq X - 2 * r * (hs X P).re + r ^ 2 * hsSq P := by
  simp only [hsSq, hs_sub_left, hs_sub_right, hs_smul_left, hs_smul_right,
    Complex.conj_ofReal, ← hs_conj X P, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.conj_re]
  ring

variable [DecidableEq ι]

/-- Coordinate basis orbital. -/
def basis (i : ι) : ι → ℂ := Pi.single i 1

omit [Fintype ι] in
@[simp] theorem basis_apply (i j : ι) : basis i j = if j = i then 1 else 0 := by
  simp [basis, Pi.single_apply]

@[simp] theorem pair_basis_left (i : ι) (v : ι → ℂ) : pair (basis i) v = v i := by
  simp [pair]

@[simp] theorem pair_basis_right (i : ι) (v : ι → ℂ) : pair v (basis i) = conj (v i) := by
  rw [← pair_conj, pair_basis_left]

@[simp] theorem mulVec_basis (X : Matrix ι ι ℂ) (i : ι) : X *ᵥ basis i = X.col i := by
  ext
  simp [mulVec, dotProduct]

theorem outer_basis (X : Matrix ι ι ℂ) : ∑ i, outer (X.col i) (basis i) = X := by
  ext
  simp [Matrix.sum_apply]

theorem basis_resolution (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∑ i : ι, outer (basis i) (basis i) = 1 := by
  convert outer_basis (1 : Matrix ι ι ℂ) using 1
  ext
  simp [Matrix.sum_apply, Matrix.one_apply]

theorem hs_one (X : Matrix ι ι ℂ) : hs 1 X = X.trace := by
  simp [hs, pair, Matrix.one_apply, Matrix.trace]

end CoulombDynamics.Fermion
