module

public import CoulombDynamics.Fermion.Quadratic

/-!
# The direct and exchange contributions of a determinant

Summing over ordered distinct labels first produces a product of lifted
observables minus their same-label term. The singly substituted states
give the direct-minus-exchange formula in the occupied orbital basis.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate

namespace CoulombDynamics.Fermion

variable {ι R : Type*} [Fintype ι] [Fintype R] [DecidableEq R]

theorem pair_vacant_eq {u : R → ι → ℂ} (hu : OrthonormalList u) (v w : ι → ℂ) :
    pair (vacant u v) (vacant u w) = pair v w - ∑ i, pair v (u i) * pair (u i) w := by
  have hz : pair (occupied u v) (vacant u w) = 0 := by
    simp [occupied, pair_sum_left, pair_smul_left, hu.pair_vacant]
  change pair (v - occupied u v) (vacant u w) = _
  rw [pair_sub_left, hz, sub_zero, vacant, pair_sub_right]
  simp [occupied, pair_sum_right, pair_smul_right, mul_comm]

theorem pair_centered {φ : ι → ℂ} (hφ : pair φ φ = 1) (f g : ι → ℂ) :
    pair (f - pair φ f • φ) (g - pair φ g • φ) =
      pair f g - pair f φ * pair φ g := by
  simp only [pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right, pair_conj,
    hφ, mul_one]
  ring

theorem slot_slot_expected (ψ : (R → ι) → ℂ) (A B : Matrix ι ι ℂ) :
    (∑ i : R, ∑ j : R,
      if i = j then 0 else pair ψ (slot i A (slot j B ψ))) =
      pair ψ (liftOne A (liftOne B ψ)) - pair ψ (liftOne (A * B) ψ) := by
  simp only [liftOne, slot_sum, pair_sum_right, ← Finset.sum_sub_distrib, slot_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [ite_true, zero_add, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun j hj => ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)

theorem OrthonormalList.lifted_product {u : R → ι → ℂ} (hu : OrthonormalList u)
    (A B : Matrix ι ι ℂ) :
    pair (slater u) (liftOne A (liftOne B (slater u))) -
      pair (slater u) (liftOne A (slater u)) * pair (slater u) (liftOne B (slater u)) =
      ∑ i, (pair (u i) ((A * B) *ᵥ u i) -
        ∑ j, pair (u i) (A *ᵥ u j) * pair (u j) (B *ᵥ u i)) := by
  have h := hu.centered_pair Aᴴ B
  rw [pair_centered hu.slater_unit,
    ← pair_liftOne A (slater u) (liftOne B (slater u)),
    ← pair_liftOne A (slater u) (slater u)] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [pair_vacant_eq hu, ← Matrix.mulVec_mulVec]
  simp only [← pair_mulVec_adj A]

/-- One direct term and one exchange term, for two occupied orbitals. -/
def directMinusExchange (A B : Matrix ι ι ℂ) (v w : ι → ℂ) : ℂ :=
  pair v (A *ᵥ v) * pair w (B *ᵥ w) - pair w (A *ᵥ v) * pair v (B *ᵥ w)

@[simp] theorem directMinusExchange_same (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    directMinusExchange A B v v = 0 := sub_self _

theorem OrthonormalList.two_body {u : R → ι → ℂ} (hu : OrthonormalList u)
    (A B : Matrix ι ι ℂ) :
    (∑ i : R, ∑ j : R, if i = j then 0 else
      pair (slater u) (slot i A (slot j B (slater u)))) =
        ∑ j, ∑ k, directMinusExchange A B (u j) (u k) := by
  rw [slot_slot_expected]
  have h := hu.lifted_product A B
  rw [Finset.sum_sub_distrib, ← hu.slater_expectation, hu.slater_expectation A,
    hu.slater_expectation B] at h
  have hx : (∑ i, ∑ j, pair (u i) (A *ᵥ u j) * pair (u j) (B *ᵥ u i)) =
      ∑ j, ∑ i, pair (u i) (A *ᵥ u j) * pair (u j) (B *ᵥ u i) := Finset.sum_comm
  rw [hx] at h
  simp only [directMinusExchange, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  linear_combination h

end CoulombDynamics.Fermion
