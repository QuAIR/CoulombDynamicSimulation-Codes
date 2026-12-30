module

public import CoulombDynamics.Partition.Overflow
import Mathlib.Tactic.Linarith

/-!
# Bypassing a whole batch

A call is exactly the identity on branches whose load exceeds the static
capacity. Matrix elements cannot cross the comparison because the load is
stored in activation labels which the child circuit preserves.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Real

variable {ι κ ν : Type*}

/-- A fixed-width call has no matrix elements between different loads. -/
def PreservesLoad (W : Matrix κ κ ℂ) (u : κ → ℕ) : Prop :=
  ∀ i j, u i ≠ u j → W i j = 0

theorem PreservesLoad.adjoint {W : Matrix κ κ ℂ} {u : κ → ℕ} (hw : PreservesLoad W u) :
    PreservesLoad Wᴴ u := by
  intro i j h
  rw [Matrix.conjTranspose_apply, hw j i h.symm, star_zero]

theorem PreservesLoad.tensor {W : Matrix κ κ ℂ} {V : Matrix ν ν ℂ}
    {u : κ → ℕ} {v : ν → ℕ} (hw : PreservesLoad W u) (hv : PreservesLoad V v) :
    PreservesLoad (W ⊗ₖ V) (addLoad u v) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  rw [Matrix.kronecker_apply]
  by_cases h₁ : u i = u k
  · have h₂ : v j ≠ v l := fun h₂ => h (congrArg₂ Nat.add h₁ h₂)
    rw [hv j l h₂, mul_zero]
  · rw [hw i k h₁, zero_mul]

variable [DecidableEq κ]

theorem controlled_preserves_load (W : Matrix κ κ ℂ) (v : ℕ) :
    PreservesLoad (controlled W) (labelLoad v) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  have hne : j ≠ l := fun he => h (by simp [labelLoad, he])
  exact Matrix.blockDiagonal_apply_ne _ _ _ hne

variable [Fintype κ]

theorem PreservesLoad.commutes {W : Matrix κ κ ℂ} {u : κ → ℕ}
    (hw : PreservesLoad W u) (c : ℕ) :
    overflow u c * W = W * overflow u c := by
  ext i j
  rw [overflow, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : u i = u j
  · rw [h, mul_comm]
  · rw [hw i j h, mul_zero, zero_mul]

/-- Coherently bypass an entire call on excessive loads. -/
def bypass (W : Matrix κ κ ℂ) (u : κ → ℕ) (c : ℕ) : Matrix κ κ ℂ :=
  W * (1 - overflow u c) + overflow u c

theorem bypass_entry (W : Matrix κ κ ℂ) (u : κ → ℕ) (c : ℕ) (i j : κ) :
    bypass W u c i j = if c < u j then (1 : Matrix κ κ ℂ) i j else W i j := by
  rw [bypass, Matrix.add_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, overflow,
    Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    split <;> simp
  · simp [hij]
    split <;> simp

theorem bypass_unitary (W : Matrix κ κ ℂ) (u : κ → ℕ) (c : ℕ)
    (hw : Wᴴ * W = 1) (h : PreservesLoad W u) : (bypass W u c)ᴴ * bypass W u c = 1 := by
  let P := overflow u c
  let V := W * (1 - P)
  have hp : Pᴴ = P := overflow_adjoint u c
  have hpp : P * P = P := overflow_square u c
  have hv : Vᴴ * V = 1 - P := by
    unfold V
    rw [gram_left _ _ _ hw, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hpp, sub_self, sub_zero]
  have hpv : P * V = 0 := by
    unfold V P
    rw [← Matrix.mul_assoc, h.commutes, Matrix.mul_assoc, Matrix.mul_sub,
      Matrix.mul_one, overflow_square, sub_self, Matrix.mul_zero]
  have hvp : Vᴴ * P = 0 := by simpa [hp] using congrArg Matrix.conjTranspose hpv
  change (V + P)ᴴ * (V + P) = 1
  rw [Matrix.conjTranspose_add, hp, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    hv, hpv, hvp, hpp, add_zero, zero_add, sub_add_cancel]

variable [Fintype ι] [DecidableEq ι]

theorem bypass_change (W : Matrix κ κ ℂ) (V : Matrix κ ι ℂ) (u : κ → ℕ) (c : ℕ)
    (hw : Wᴴ * W = 1) :
    ‖bypass W u c * V - W * V‖ ≤ 2 * ‖overflow u c * V‖ := by
  have heq : bypass W u c * V - W * V = overflow u c * V - W * (overflow u c * V) := by
    rw [bypass, Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
    abel
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul_isometry W _ hw, two_mul]

theorem bypass_error (W : Matrix κ κ ℂ) (V : Matrix κ ι ℂ) (u : κ → ℕ)
    (p h δ w : ℝ) (S : ℕ) (hW : Wᴴ * W = 1) (hd : h < δ) (hw : 0 < w)
    (hu : ∀ i, u i ≤ S) (hm : HasMoment V u (p + h) w S) :
    ‖bypass W u (capacity p δ S) * V - W * V‖ ≤ 2 * exp (-((δ - h) ^ 2 * S / w)) :=
  (bypass_change W V u _ hW).trans <| mul_le_mul_of_nonneg_left
    (overflow_amplitude_le V u p h δ w S hd hw hu hm) (by norm_num)

/-- One replacement. Later operations act on the possibly imperfect state
and the local error need only be bounded on the ideal prefix. -/
theorem replace_step (W W' : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ) {r s : ℝ}
    (hw : Wᴴ * W = 1) (hprev : ‖A - B‖ ≤ r) (hlocal : ‖W * B - W' * B‖ ≤ s) :
    ‖W * A - W' * B‖ ≤ r + s := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (W * B) _).trans (add_le_add ?_ hlocal)
  rw [← Matrix.mul_sub, norm_mul_isometry W _ hw]
  exact hprev

theorem replace_same (W : Matrix κ κ ℂ) (A B : Matrix κ ι ℂ) {r : ℝ}
    (hw : Wᴴ * W = 1) (hprev : ‖A - B‖ ≤ r) :
    ‖W * A - W * B‖ ≤ r := by
  rw [← Matrix.mul_sub, norm_mul_isometry W _ hw]
  exact hprev

end CoulombDynamics.Partition
