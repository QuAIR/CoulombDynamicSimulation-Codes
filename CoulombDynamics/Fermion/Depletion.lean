module

public import CoulombDynamics.Fermion.Condition

/-!
# Depletion and finite resolutions of the identity

The fraction of particles outside an occupied subspace can be computed on
any label in an alternating state. We track unnormalized masses through a
finite frame measurement, including its zero-weight branches.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate

namespace CoulombDynamics.Fermion

variable {ι R κ : Type*} [Fintype ι]

/-- Squared norm of an unnormalized amplitude. -/
def mass (v : ι → ℂ) : ℝ := (pair v v).re

theorem mass_nonneg (v : ι → ℂ) : 0 ≤ mass v := pair_self_nonneg _

@[simp] theorem mass_zero : mass (0 : ι → ℂ) = 0 := by simp [mass]

theorem mass_of_pair {v : ι → ℂ} (h : pair v v = 1) : mass v = 1 := by simp [mass, h]

variable [Fintype R] [DecidableEq R]

/-- Squared depletion on one label, without assuming a normalized input. -/
def miss (i : R) (P : Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) := mass (ψ - slot i P ψ)

/-- Total missing occupation, with the norm of the original state retained. -/
def missing (P : Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) : ℝ :=
  Fintype.card R * mass ψ - (pair ψ (liftOne P ψ)).re

theorem missing_sum (P : Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) :
    missing P ψ = ∑ i, (mass ψ - (pair ψ (slot i P ψ)).re) := by
  simp [missing, liftOne, pair_sum_right, Finset.sum_sub_distrib]

variable {S : Type*} [Fintype S] [DecidableEq S] {u : S → ι → ℂ}

namespace OrthonormalList

variable (hu : OrthonormalList u)

include hu

theorem slot_projector_mass (i : R) (ψ : (R → ι) → ℂ) :
    mass (slot i (projector u) ψ) = (pair ψ (slot i (projector u) ψ)).re := by
  have he : pair ψ (slot i (projector u) ψ) =
      pair (slot i (projector u) ψ) (slot i (projector u) ψ) := by
    conv_lhs => rw [← hu.projector_idem, slot_mul, pair_slot, projector_adj]
  exact congrArg Complex.re he.symm

theorem miss_eq (i : R) (ψ : (R → ι) → ℂ) :
    miss i (projector u) ψ = mass ψ - (pair ψ (slot i (projector u) ψ)).re := by
  have he := hu.slot_projector_mass i ψ
  unfold miss mass
  unfold mass at he
  simp only [pair_sub_left, pair_sub_right, Complex.sub_re, he]
  rw [pair_slot, projector_adj]
  ring

theorem slot_mass_le (i : R) (ψ : (R → ι) → ℂ) : mass (slot i (projector u) ψ) ≤ mass ψ := by
  apply sub_nonneg.mp
  rw [hu.slot_projector_mass, ← hu.miss_eq]
  exact mass_nonneg _

theorem miss_le (i : R) (ψ : (R → ι) → ℂ) : miss i (projector u) ψ ≤ mass ψ := by
  rw [hu.miss_eq, ← hu.slot_projector_mass]
  exact sub_le_self _ (mass_nonneg _)

theorem miss_eq_of_alternating {ψ : (R → ι) → ℂ} (h : Alternating ψ) (i j : R) :
    miss i (projector u) ψ = miss j (projector u) ψ := by
  rw [hu.miss_eq, hu.miss_eq, h.pair_slot_eq h _ i j]

theorem missing_eq (ψ : (R → ι) → ℂ) :
    missing (projector u) ψ = ∑ i, miss i (projector u) ψ := by
  simp only [missing_sum, hu.miss_eq]

theorem missing_of_alternating {ψ : (R → ι) → ℂ} (h : Alternating ψ) (j : R) :
    missing (projector u) ψ = Fintype.card R * miss j (projector u) ψ := by
  rw [hu.missing_eq]
  simp_rw [fun i => hu.miss_eq_of_alternating h i j]
  simp

omit hu in
theorem miss_slater {u : R → ι → ℂ} (h : OrthonormalList u) (j : R) :
    miss j (projector u) (slater u) = 0 := by
  simp [miss, h.slot_projector_slater]

end OrthonormalList

variable [DecidableEq ι] [Fintype κ]

/-- Finite one-body frame, with weights absorbed into the vectors. -/
def IsFrame (Y : κ → ι → ℂ) : Prop := ∑ k, outer (Y k) (Y k) = 1

variable {Y : κ → ι → ℂ}

theorem IsFrame.pair_sum (hY : IsFrame Y) (j : R) (ψ φ : (R → ι) → ℂ) :
    ∑ k, pair (condition j (Y k) ψ) (condition j (Y k) φ) = pair ψ φ := by
  simp only [pair_condition, ← pair_sum_right, ← slot_sum_op, show ∑ k, outer (Y k) (Y k) = 1
    from hY, slot_one]

theorem IsFrame.mass_sum (hY : IsFrame Y) (j : R) (ψ : (R → ι) → ℂ) :
    ∑ k, mass (condition j (Y k) ψ) = mass ψ := by
  simp only [mass, ← Complex.re_sum, hY.pair_sum]

omit [DecidableEq S] in
theorem IsFrame.projected_mass (hY : IsFrame Y) (j : R) (u : S → ι → ℂ)
    (ψ : (R → ι) → ℂ) :
    ∑ k, mass (condition j (projector u *ᵥ Y k) ψ) = mass (slot j (projector u) ψ) := by
  simpa only [condition_slot, projector_adj] using hY.mass_sum j (slot j (projector u) ψ)

omit [DecidableEq S] in
theorem IsFrame.removed_mass (hY : IsFrame Y) (j : R) (u : S → ι → ℂ)
    (ψ : (R → ι) → ℂ) :
    ∑ k, mass (condition j (Y k) ψ - condition j (projector u *ᵥ Y k) ψ) =
      miss j (projector u) ψ := by
  rw [miss, ← hY.mass_sum j (ψ - slot j (projector u) ψ)]
  have hd (v : ι → ℂ) (φ : (R → ι) → ℂ) :
      condition j v (ψ - φ) = condition j v ψ - condition j v φ := by
    ext
    simp [condition, mul_sub, Finset.sum_sub_distrib]
  simp only [hd, condition_slot, projector_adj]

theorem IsFrame.projected_missing (hY : IsFrame Y) (hu : OrthonormalList u) (j : R)
    {ψ : (R → ι) → ℂ} (h : Alternating ψ) :
    ∑ k, missing (projector u) (condition j (projector u *ᵥ Y k) ψ) ≤
      Fintype.card (Remaining j) * miss j (projector u) ψ := by
  simp only [hu.missing_eq]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : Remaining j, miss j (projector u) ψ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have he (v : ι → ℂ) :
          condition j v (ψ - slot i.val (projector u) ψ) =
            condition j v ψ - slot i (projector u) (condition j v ψ) := by
        rw [← condition_slot_ne]
        funext x
        simp [condition, mul_sub, Finset.sum_sub_distrib]
      simp only [miss, ← he, hY.projected_mass]
      exact (hu.slot_mass_le _ _).trans_eq (hu.miss_eq_of_alternating h i.val j)
    _ = _ := by simp

end CoulombDynamics.Fermion
