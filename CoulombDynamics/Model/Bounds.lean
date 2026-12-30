module

public import CoulombDynamics.Model.Contraction
public import CoulombDynamics.Model.Scales
public import CoulombDynamics.Model.Picture
public import CoulombDynamics.Frame.Shell

/-!
# Uniform operator norm bounds

These coarse estimates are used for rounding and for the short final part
of a cluster of returns. They do not impose a bound on an individual charge.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Model

open Matrix CoulombDynamics.Frame
open scoped Matrix.Norms.L2Operator

variable {n m g : ℕ}

theorem Parameters.total_nonneg (p : Parameters) : 0 ≤ p.total :=
  Finset.sum_nonneg (fun a _ => (p.charge_pos a).le)

theorem norm_phase (v : Lattice) (y : Fin 3 → ℝ) : ‖phase v y‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

theorem norm_sourceCoeff (p : Parameters) (v : Lattice) :
    ‖sourceCoeff p v‖ ≤ p.total := by
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro a _
  rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (p.charge_pos a).le]

theorem norm_pairTerm (p : Parameters) (i j : Fin n) (v : Lattice) :
    ‖(pairTerm p i j v : Op n m g)‖ ≤ weight p v := by
  rw [pairTerm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg p v)]
  exact mul_le_of_le_one_right (weight_nonneg p v) (shift_norm_le_one _)

theorem norm_nuclearTerm (p : Parameters) (i : Fin n) (v : Lattice) :
    ‖(nuclearTerm p i v : Op n m g)‖ ≤ weight p v * p.total := by
  rw [nuclearTerm, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (weight_nonneg p v)]
  exact (mul_le_of_le_one_right (mul_nonneg (weight_nonneg p v) (norm_nonneg _))
    (shift_norm_le_one _)).trans (mul_le_mul_of_nonneg_left
    (norm_sourceCoeff p v) (weight_nonneg p v))

theorem weight_transfer_bound (p : Parameters) (m : ℕ) :
    (∑ r : Momentum (2*m), weight p (idx r)) ≤ 52 * p.cutoff m := by
  apply (weight_sum_le p (2*m)).trans
  unfold Parameters.cutoff
  push_cast
  exact le_of_eq (by ring)

theorem norm_pair (p : Parameters) (i j : Fin n) :
    ‖(pair p i j : Op n m g)‖ ≤ 52 * p.cutoff m :=
  (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun _ _ => norm_pairTerm p i j _).trans
    (weight_transfer_bound p m)

theorem norm_nuclear (p : Parameters) (i : Fin n) :
    ‖(nuclear p i : Op n m g)‖ ≤ 52 * p.cutoff m * p.total := by
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum
    fun _ _ => norm_nuclearTerm p i _).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (weight_transfer_bound p m) p.total_nonneg

theorem norm_electron (p : Parameters) :
    ‖(electron p : Op n m g)‖ ≤ n * ((n : ℝ) * (52 * p.cutoff m)) := by
  have he (i j : Fin n) : ‖(if i < j then pair p i j else 0 : Op n m g)‖ ≤
      52 * p.cutoff m := by
    split
    · exact norm_pair p i j
    · rw [norm_zero]
      exact mul_nonneg (by norm_num) (p.cutoff_nonneg m)
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => he i j)).trans ?_
  simp

theorem norm_V (p : Parameters) :
    ‖(V p : Op n m g)‖ ≤ 52 * n * (n + p.total) * p.cutoff m := by
  refine (norm_sub_le _ _).trans <| (add_le_add (norm_electron p)
    ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ => norm_nuclear p i)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem kinetic_bound (p : Parameters) (x : Config n m g) :
    kinetic p x ≤ 6 * Real.pi ^ 2 * n * (p.cutoff m) ^ 2 := by
  unfold kinetic
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => sq_bound (x i).1)
    (by positivity : 0 ≤ 2 * Real.pi ^ 2 / p.side ^ 2)).trans ?_
  simp only [Parameters.cutoff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem norm_A (p : Parameters) :
    ‖(A p : Op n m g)‖ ≤ 6 * Real.pi ^ 2 * n * (p.cutoff m) ^ 2 := by
  rw [A, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
  intro x
  have hk : 0 ≤ kinetic p x :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Complex.norm_real, Real.norm_of_nonneg hk]
  exact kinetic_bound p x

theorem norm_H (p : Parameters) :
    ‖(H p : Op n m g)‖ ≤ 6 * Real.pi ^ 2 * n * (p.cutoff m) ^ 2 +
      52 * n * (n + p.total) * p.cutoff m :=
  (norm_add_le _ _).trans (add_le_add (norm_A p) (norm_V p))

theorem norm_lab_sub (p : Parameters) (s t : ℝ) :
    ‖(lab p s : Op n m g) - lab p t‖ ≤ |s - t| * ‖(H p : Op n m g)‖ := by
  apply (evolve_lipschitz (H_hermitian p) (H_hermitian p) s t).trans
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]

theorem norm_free_sub (p : Parameters) (s t : ℝ) :
    ‖(free p s : Op n m g) - free p t‖ ≤ |s - t| * ‖(A p : Op n m g)‖ := by
  apply (evolve_lipschitz (A_hermitian p) (A_hermitian p) s t).trans
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]

theorem norm_target_sub (b : Picture) (p : Parameters) (s t : ℝ) :
    ‖(target b p s : Op n m g) - target b p t‖ ≤
      |s - t| * (‖(H p : Op n m g)‖ + ‖(A p : Op n m g)‖) := by
  rw [mul_add]
  cases b with
  | laboratory => exact (norm_lab_sub p s t).trans (le_add_of_nonneg_right (by positivity))
  | interaction =>
    apply (norm_sub_le_norm_sub_add_norm_sub _ (free p (-s) * lab p t) _).trans
    simp only [target, interaction, ← mul_sub, ← sub_mul]
    apply add_le_add
    · exact (norm_mul_le _ _).trans <| (mul_le_of_le_one_left (norm_nonneg _)
        (CStarRing.norm_le_one_of_mem_unitary (free_unitary p _))).trans (norm_lab_sub p s t)
    · refine (norm_mul_le _ _).trans <| (mul_le_of_le_one_right (norm_nonneg _)
        (CStarRing.norm_le_one_of_mem_unitary (lab_unitary p _))).trans ?_
      simpa only [neg_sub_neg, abs_sub_comm t s] using
        (norm_free_sub (n:=n) (m:=m) (g:=g) p (-s) (-t))

end CoulombDynamics.Model
