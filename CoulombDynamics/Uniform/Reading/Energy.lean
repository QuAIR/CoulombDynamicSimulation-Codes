module

public import CoulombDynamics.Uniform.Reading.Charges
public import CoulombDynamics.Uniform.Reading.Geometry
public import CoulombDynamics.Model.Picture

/-!
# Stability on every physical instance sharing the same readings
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Reading

open Model CoulombDynamics.Frame

open scoped Matrix.Norms.L2Operator

variable {p : Parameters} {T : ℝ} {n m g C b : ℕ}

abbrev nominal (s : Supply p T) (b : ℕ) := (capture s (b+6)).model (b+6)

abbrev copies (s : Supply p T) (b : ℕ) := (common s (b:=b+6) (by omega)).Replica

abbrev rows (s : Supply p T) (b n : ℕ) := recordCount n (copies s b)

theorem rows_le (s : Supply p T) (b : ℕ) (hn : 1 ≤ n) (ha : p.Admissible n C) :
    rows s b n ≤ (2+3*C)*n :=
  (common s (b:=b+6) (by omega)).size_upper hn ha

def coefficient (N m b : ℕ) := 2710 * (N:ℝ)^2 * (m:ℝ)^2 * unitError b

theorem dominates (s : Supply p T) (b n m : ℕ) :
    6 * n * (m : ℝ)^2 * unitError b ≤ 6 * (rows s b n : ℝ)^2 * (m : ℝ)^2 * unitError b := by
  have hn : (n:ℝ) ≤ (rows s b n:ℝ)^2 := recordCount_le_sq
  have := unitError_pos b
  gcongr

theorem kinetic_close (s : Supply p T) (b : ℕ) :
    ‖(A p : Op n m g) - A (nominal s b)‖ ≤ coefficient (rows s b n) m b := by
  apply (kinetic_estimate s b).trans
  apply (dominates s b n m).trans
  unfold coefficient
  have := unitError_pos b
  gcongr
  norm_num

theorem physical_close (s : Supply p T) (b : ℕ) (hm : 1 ≤ m) :
    ‖(H p : Op n m g) - H (nominal s b)‖ ≤ coefficient (rows s b n) m b := by
  have hs : |p.side⁻¹ - (nominal s b).side⁻¹| ≤ 2*unitError b :=
    (side_error s (b+6)).trans (mul_le_mul_of_nonneg_left (smaller b) (by norm_num))
  let c := common s (b:=b+6) (by omega)
  let d := coarse (nominal s b)
  have h : TableClose c.exactTable d.exactTable (unitError b) :=
    tables s (by omega) (smaller b)
  have hV : ‖(V p : Op n m g) - V (nominal s b)‖ ≤
      2704 * (rows s b n:ℝ)^2 * (m:ℝ)^2 * unitError b := by
    rw [← c.exact_potential,← d.exact_potential]
    exact potential_error hs h (unitError_pos b).le hm
  rw [H,H,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add
    ((kinetic_estimate s b).trans (dominates s b n m)) hV).trans_eq ?_)
  unfold coefficient
  ring

theorem norm_le (s : Supply p T) (b : ℕ) :
    ‖(H (nominal s b) : Op n m g)‖ ≤
      148 * (rows s b n:ℝ)^2 * (m:ℝ)^2 := by
  let c := coarse (nominal s b)
  rw [← c.exact_H]
  exact system_norm _ _ (prefactor_nonnegative _) (prefactor_le _)

theorem lab_bound (s : Supply p T) (b : ℕ) (hm : 1 ≤ m) {t t' : ℝ} (ht : 0 ≤ t)
    (hu : t ≤ T) (hc : |t-t'| ≤ 2*unitError b) :
    ‖(lab p t : Op n m g) - lab (nominal s b) t'‖ ≤ roundingBudget (rows s b n) m T b := by
  have := unitError_pos b
  apply (rounded_error (H_hermitian p).eq (H_hermitian (nominal s b)).eq ht t').trans
  apply (add_le_add
    (mul_le_mul hu (physical_close s b hm) (norm_nonneg _) (ht.trans hu))
    (mul_le_mul hc (norm_le s b) (norm_nonneg _) (by positivity))).trans
  unfold roundingBudget coefficient
  linarith [show 0 ≤ (rows s b n:ℝ)^2 * (m:ℝ)^2 * unitError b by positivity]

theorem free_bound (s : Supply p T) (b : ℕ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ T) :
    ‖(free p (-t) : Op n m g) - free (nominal s b) (-t)‖ ≤
      roundingBudget (rows s b n) m T b := by
  have := unitError_pos b
  apply (evolve_lipschitz (A_hermitian p) (A_hermitian (nominal s b)) (-t) (-t)).trans
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ht]
  apply (mul_le_mul (hu.trans (le_add_of_nonneg_left zero_le_one))
    (kinetic_close s b) (norm_nonneg _) (by linarith)).trans_eq
  unfold roundingBudget coefficient
  ring

end CoulombDynamics.Uniform.Reading
