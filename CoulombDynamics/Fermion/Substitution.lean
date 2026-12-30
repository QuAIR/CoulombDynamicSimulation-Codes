module

public import CoulombDynamics.Fermion.Slater

/-!
# Orbital substitution identities

The observable summed over all labels acts by the sum of the single orbital
substitutions. In particular the density of an orthonormal determinant is the
orthogonal projection onto its occupied orbitals.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate

namespace CoulombDynamics.Fermion

variable {ι R : Type*} [Fintype R] [DecidableEq R] [Fintype ι]

theorem slot_productState (i : R) (X : Matrix ι ι ℂ) (u : R → ι → ℂ) :
    slot i X (productState u) = productState (Function.update u i (X *ᵥ u i)) := by
  ext x
  simp only [productState, slot]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]

theorem slot_permuted_product (i : R) (X : Matrix ι ι ℂ) (u : R → ι → ℂ)
    (σ : Equiv.Perm R) :
    slot i X (productState (u ∘ σ)) =
      productState ((Function.update u (σ i) (X *ᵥ u (σ i))) ∘ σ) := by
  rw [slot_productState]
  congr 1
  funext j
  by_cases h : j = i
  · simp [h]
  simp [Function.update_of_ne h, Function.update_of_ne (σ.injective.ne h)]

theorem liftOne_alternant (X : Matrix ι ι ℂ) (u : R → ι → ℂ) :
    liftOne X (alternant u) = ∑ j, alternant (Function.update u j (X *ᵥ u j)) := by
  simp only [liftOne, alternant_eq_sum, slot_sum, slot_smul, slot_permuted_product]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact Fintype.sum_equiv σ _ _ fun _ => rfl

theorem liftOne_slater (X : Matrix ι ι ℂ) (u : R → ι → ℂ) :
    liftOne X (slater u) = ∑ j, slater (Function.update u j (X *ᵥ u j)) := by
  simp only [slater, liftOne, slot_smul, ← Finset.smul_sum]
  rw [← liftOne_alternant]
  rfl

omit [Fintype ι] in
theorem alternant_update (u : R → ι → ℂ) (i : R) (y : ι → ℂ) (x : R → ι) :
    alternant (Function.update u i y) x =
      ((Matrix.of fun j k : R => u k (x j)).updateCol i (y ∘ x)).det := by
  unfold alternant
  congr 1
  ext j k
  by_cases h : k = i <;> simp [h]

omit [Fintype ι] in
theorem slater_update_add (u : R → ι → ℂ) (i : R) (x y : ι → ℂ) :
    slater (Function.update u i (x + y)) =
      slater (Function.update u i x) + slater (Function.update u i y) := by
  funext p
  simp only [slater, Pi.add_apply, Pi.smul_apply, alternant_update]
  have he : (x + y) ∘ p = x ∘ p + y ∘ p := rfl
  rw [he, Matrix.det_updateCol_add, smul_add]

/-- Projection of an orbital onto the occupied span when the list is orthonormal. -/
def occupied (u : R → ι → ℂ) (y : ι → ℂ) : ι → ℂ := ∑ i, pair (u i) y • u i

theorem slater_update_occupied (u : R → ι → ℂ) (i : R) (y : ι → ℂ) :
    slater (Function.update u i (occupied u y)) = pair (u i) y • slater u := by
  funext p
  simp only [slater, Pi.smul_apply, alternant_update]
  have he : occupied u y ∘ p =
      (fun k => ∑ j, pair (u j) y • (Matrix.of fun a b : R => u b (p a)) k j) := by
    funext k
    simp [occupied]
  rw [he, Matrix.det_updateCol_sum]
  exact smul_comm _ _ _

/-- Unoccupied component of a test orbital. -/
def vacant (u : R → ι → ℂ) (y : ι → ℂ) : ι → ℂ := y - occupied u y

theorem slater_substitute (u : R → ι → ℂ) (i : R) (y : ι → ℂ) :
    slater (Function.update u i y) =
      pair (u i) y • slater u + slater (Function.update u i (vacant u y)) := by
  rw [← slater_update_occupied, ← slater_update_add, vacant, add_sub_cancel]

theorem OrthonormalList.pair_occupied {u : R → ι → ℂ} (hu : OrthonormalList u)
    (i : R) (y : ι → ℂ) : pair (u i) (occupied u y) = pair (u i) y := by
  simp [occupied, pair_sum_right, pair_smul_right, hu.pair_eq]

theorem OrthonormalList.pair_vacant {u : R → ι → ℂ} (hu : OrthonormalList u)
    (i : R) (y : ι → ℂ) : pair (u i) (vacant u y) = 0 := by
  rw [vacant, pair_sub_right, hu.pair_occupied, sub_self]

theorem OrthonormalList.vacant_pair {u : R → ι → ℂ} (hu : OrthonormalList u)
    (i : R) (y : ι → ℂ) : pair (vacant u y) (u i) = 0 := by
  rw [← pair_conj, hu.pair_vacant, map_zero]

theorem OrthonormalList.vacant_norm_le {u : R → ι → ℂ} (hu : OrthonormalList u)
    (y : ι → ℂ) : (pair (vacant u y) (vacant u y)).re ≤ (pair y y).re := by
  have ho : pair (occupied u y) (vacant u y) = 0 := by
    simp [occupied, pair_sum_left, pair_smul_left, hu.pair_vacant]
  have hr : pair (vacant u y) (occupied u y) = 0 := by rw [← pair_conj, ho, map_zero]
  have he : vacant u y + occupied u y = y := sub_add_cancel _ _
  calc
    _ ≤ (pair (vacant u y + occupied u y) (vacant u y + occupied u y)).re := by
      simp only [pair_add_left, pair_add_right, ho, hr, add_zero, zero_add, Complex.add_re]
      exact le_add_of_nonneg_right (pair_self_nonneg _)
    _ = _ := by rw [he]

theorem OrthonormalList.pair_substitution {u : R → ι → ℂ} (hu : OrthonormalList u)
    (i : R) (y : ι → ℂ) : pair (slater u) (slater (Function.update u i y)) = pair (u i) y := by
  rw [slater_substitute, pair_add_right, pair_smul_right, hu.slater_unit, mul_one,
    add_eq_left, pair_slater]
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro j
  simp [hu.pair_vacant]

theorem OrthonormalList.slater_expectation {u : R → ι → ℂ} (hu : OrthonormalList u)
    (X : Matrix ι ι ℂ) :
    pair (slater u) (liftOne X (slater u)) = ∑ i, pair (u i) (X *ᵥ u i) := by
  simp only [liftOne_slater, pair_sum_right, hu.pair_substitution]

end CoulombDynamics.Fermion
