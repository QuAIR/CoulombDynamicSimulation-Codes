module

public import CoulombDynamics.Model.Single

/-!
# Norm of a partial translation

At a cutoff, an input column without an image contributes zero to the
Gram matrix. No extension to a cyclic translation is used.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Model

open Matrix
open scoped Matrix.Norms.L2Operator

theorem partial_norm_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℂ) (R : α → α → Prop) [∀ x y, Decidable (R x y)]
    (hB : ∀ x y, B x y = if R x y then 1 else 0)
    (hf : ∀ {x x' y}, R x y → R x' y → x = x')
    (hi : ∀ {x y y'}, R x y → R x y' → y = y') : ‖B‖ ≤ 1 := by
  classical
  let d : α → ℂ := fun y => if ∃ x, R x y then 1 else 0
  have h : Bᴴ * B = diagonal d := by
    ext y z
    rw [Matrix.mul_apply]
    by_cases hy : ∃ x, R x y
    · obtain ⟨x,hxy⟩ := hy
      rw [Finset.sum_eq_single x]
      · rw [conjTranspose_apply, hB, ite_eq_left hxy, star_one, one_mul, hB, diagonal_apply]
        by_cases hz : y = z
        · subst z
          simp [d, hxy, show ∃ w, R w y from ⟨x,hxy⟩]
        · rw [ite_eq_right hz, ite_eq_right (fun hxz => hz (hi hxy hxz))]
      · intro w _ hw
        rw [conjTranspose_apply, hB, ite_eq_right (fun hw' => hw (hf hw' hxy)),
          star_zero, zero_mul]
      · simp
    · have hn : ∀ x, ¬ R x y := not_exists.mp hy
      simp [conjTranspose_apply, hB, hn, diagonal_apply, d]
  have hn : ‖B‖ * ‖B‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, h, l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro y
    dsimp [d]
    split <;> simp
  nlinarith

variable {n m g : ℕ}

theorem shift_norm_le_one (d : Fin n → Lattice) : ‖(shift d : Op n m g)‖ ≤ 1 := by
  classical
  exact partial_norm_le_one _ (Moves d) (fun x y => shift_apply d x y) moves_unique_output moves_unique_input

theorem singleShift_norm_le_one (v : Lattice) :
    ‖(singleShift v : Matrix (Record m g) (Record m g) ℂ)‖ ≤ 1 := by
  refine partial_norm_le_one _ (fun x y => x.2 = y.2 ∧ idx x.1 = idx y.1 + v)
    (singleShift_apply v) ?_ ?_
  · intro x z y hx hz
    exact Prod.ext (idx_injective m (hx.2.trans hz.2.symm)) (hx.1.trans hz.1.symm)
  · intro x y z hy hz
    exact Prod.ext (idx_injective m (add_right_cancel (hy.2.symm.trans hz.2)))
      (hy.1.symm.trans hz.1)

end CoulombDynamics.Model
