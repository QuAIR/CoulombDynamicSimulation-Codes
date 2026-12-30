module

public import CoulombDynamics.Fermion.Slot

/-!
# Slater determinants

The overlap of two Slater determinants is the determinant of the mixed Gram
matrix, with no orthogonality assumption. Substitution of one orbital in a
Slater determinant implements a one-particle observable summed over the slots.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate

namespace CoulombDynamics.Fermion

variable {ι R : Type*} [Fintype R] [DecidableEq R]

/-- Product state for the list of labelled orbitals. -/
def productState (u : R → ι → ℂ) (x : R → ι) : ℂ := ∏ i, u i (x i)

/-- Unnormalized determinant in the position basis. -/
def alternant (u : R → ι → ℂ) (x : R → ι) : ℂ :=
  (Matrix.of fun i j : R => u j (x i)).det

/-- Normalization for ordered tuples of records. -/
def slaterScale (R : Type*) [Fintype R] [DecidableEq R] : ℂ :=
  ((Real.sqrt (Fintype.card (Equiv.Perm R)) : ℝ) : ℂ)⁻¹

/-- Normalized exterior product for an orthonormal list of orbitals. -/
def slater (u : R → ι → ℂ) : (R → ι) → ℂ :=
  slaterScale R • alternant u

theorem alternant_permute (u : R → ι → ℂ) (x : R → ι) (σ : Equiv.Perm R) :
    alternant u (x ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * alternant u x := by
  exact Matrix.det_permute σ (Matrix.of fun i j : R => u j (x i))

theorem slater_alternating (u : R → ι → ℂ) : Alternating (slater u) := by
  intro i j h x
  simp [slater, alternant_permute, Equiv.Perm.sign_swap h]

omit [Fintype R] in
theorem alternating_diagonal {ψ : (R → ι) → ℂ} (h : Alternating ψ)
    {i j : R} (hij : i ≠ j) (x : R → ι) (hx : x i = x j) : ψ x = 0 := by
  have he : x ∘ Equiv.swap i j = x := by
    ext k
    by_cases hi : k = i
    · simp [hi, hx]
    by_cases hj : k = j
    · simp [hj, hx]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hp := h i j hij x
  rw [he] at hp
  linear_combination hp / 2

/-- The sign, viewed as a complex scalar. -/
def parity (σ : Equiv.Perm R) : ℂ := ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

theorem parity_cases (σ : Equiv.Perm R) : parity σ = 1 ∨ parity σ = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [parity, h]

theorem det_as_sum (A : Matrix R R ℂ) :
    A.det = ∑ σ : Equiv.Perm R, parity σ * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem alternant_eq_sum (u : R → ι → ℂ) :
    alternant u = ∑ σ : Equiv.Perm R, parity σ • productState (u ∘ σ) := by
  funext x
  simp [alternant, det_as_sum, productState]

variable [Fintype ι]

/-- Mixed Gram matrix of two orbital lists. -/
def gram (u v : R → ι → ℂ) : Matrix R R ℂ := Matrix.of fun i j => pair (u i) (v j)

omit [Fintype R] [DecidableEq R] in
@[simp] theorem gram_apply (u v : R → ι → ℂ) (i j : R) :
    gram u v i j = pair (u i) (v j) := rfl

theorem pair_productState (u v : R → ι → ℂ) :
    pair (productState u) (productState v) = ∏ i, pair (u i) (v i) := by
  simp only [pair, productState, map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => conj (u i y) * v i y)).symm

theorem pair_product_alternant (u v : R → ι → ℂ) :
    pair (productState u) (alternant v) = (gram u v).det := by
  simp only [alternant_eq_sum, pair_sum_right, pair_smul_right, pair_productState,
    Function.comp_apply, det_as_sum, gram_apply]

theorem gram_permute (u v : R → ι → ℂ) (σ : Equiv.Perm R) :
    (gram (u ∘ σ) v).det = parity σ * (gram u v).det := by
  exact Matrix.det_permute σ (gram u v)

theorem pair_alternant (u v : R → ι → ℂ) :
    pair (alternant u) (alternant v) =
      (Fintype.card (Equiv.Perm R) : ℂ) * (gram u v).det := by
  rw [alternant_eq_sum u, pair_sum_left]
  calc
    _ = ∑ _σ : Equiv.Perm R, (gram u v).det := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pair_smul_left, pair_product_alternant, gram_permute]
      rcases parity_cases σ with h | h <;> simp [h]
    _ = _ := by simp

theorem slaterScale_normalizes (R : Type*) [Fintype R] [DecidableEq R] :
    conj (slaterScale R) * slaterScale R * (Fintype.card (Equiv.Perm R) : ℂ) = 1 := by
  let d := Fintype.card (Equiv.Perm R)
  have hd : (0 : ℝ) < d := by exact_mod_cast Fintype.card_pos
  have hs : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by
    exact_mod_cast Real.sq_sqrt hd.le
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [slaterScale, map_inv₀, Complex.conj_ofReal, ← sq, inv_pow]
  rw [hs, inv_mul_cancel₀ hn]

/-- The determinantal overlap identity for arbitrary orbital lists. -/
theorem pair_slater (u v : R → ι → ℂ) : pair (slater u) (slater v) = (gram u v).det := by
  rw [slater, slater, pair_smul_left, pair_smul_right, pair_alternant]
  simp only [← mul_assoc, slaterScale_normalizes, one_mul]

/-- The Gram identity includes both orthogonality and normalization. -/
def OrthonormalList (u : R → ι → ℂ) : Prop := gram u u = 1

omit [Fintype R] in
theorem OrthonormalList.pair_eq {u : R → ι → ℂ} (hu : OrthonormalList u) (i j : R) :
    pair (u i) (u j) = if i = j then 1 else 0 := by
  rw [← gram_apply, show gram u u = 1 from hu, Matrix.one_apply]

theorem OrthonormalList.slater_unit {u : R → ι → ℂ} (hu : OrthonormalList u) :
    pair (slater u) (slater u) = 1 := by
  rw [pair_slater, show gram u u = 1 from hu, Matrix.det_one]

/-- Two distinct basis modes give a nonzero normalized fermion state. -/
theorem two_electron [DecidableEq ι] (a b : ι) (hab : a ≠ b) :
    ∃ ψ : (Fin 2 → ι) → ℂ, Alternating ψ ∧ pair ψ ψ = 1 := by
  let u : Fin 2 → ι → ℂ := ![Pi.single a 1, Pi.single b 1]
  refine ⟨slater u, slater_alternating u, OrthonormalList.slater_unit ?_⟩
  unfold OrthonormalList
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u, pair, Pi.single_apply, hab, Ne.symm hab]

end CoulombDynamics.Fermion
