module

public import CoulombDynamics.Frame.Sample

/-!
# Physical evolution after rounding

If the rounded inverse side length is zero, the rounded program is empty.
Otherwise the clamped prefactor defines one consistent kinetic energy
for all phases, cutoffs and inverse-gap tests.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

variable {n m g b : ℕ} {p : Parameters} {T : ℝ}

theorem CoarseCharges.physical_norm (a : CoarseCharges p) :
    ‖(H p : Op n m g)‖ ≤ 148 * (recordCount n a.Replica : ℝ)^2 * (m : ℝ)^2 * p.side⁻¹ := by
  have hp : 0 ≤ p.side⁻¹ := inv_nonneg.mpr p.side_pos.le
  rw [← a.exact_H]
  apply (norm_add_le _ _).trans
  apply (add_le_add (kinetic_norm (prefactor_nonnegative p))
    (potential_bare_bound p a.exactTable).opNorm).trans
  have hm : (m : ℝ) ≤ (m : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide) _
  have hΛ : p.cutoff m ≤ (m : ℝ)^2 * p.side⁻¹ := by
    rw [Parameters.cutoff, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hm hp
  apply le_trans (b := 32 * p.side⁻¹ * ((recordCount n a.Replica : ℝ)^2 * (3 * (m : ℝ)^2)) +
    52 * (recordCount n a.Replica : ℝ)^2 * ((m : ℝ)^2 * p.side⁻¹))
  · exact add_le_add (mul_le_mul (prefactor_upper p)
      (mul_le_mul_of_nonneg_right recordCount_le_sq (by positivity)) (by positivity)
      (by positivity)) (mul_le_mul_of_nonneg_left hΛ (by positivity))
  · exact le_of_eq (by ring)

def roundingBudget (N m : ℕ) (T : ℝ) (b : ℕ) :=
  2710 * (N : ℝ)^2 * (m : ℝ)^2 * (1+T) * unitError b

namespace ScalarSample

variable (r : ScalarSample p T b)

def roundedHamiltonian (h : 0 < r.beta) : Op n m g :=
  kinetic (energy r.kappa) + potential (r.box h) r.table

theorem rounded_adjoint (h : 0 < r.beta) :
    (r.roundedHamiltonian h : Op n m g)ᴴ = r.roundedHamiltonian h := by
  rw [roundedHamiltonian, conjTranspose_add, kinetic_hermitian, potential_adjoint]

theorem rounded_norm (h : 0 < r.beta) :
    ‖(r.roundedHamiltonian h : Op n m g)‖ ≤ 148 * (r.records n : ℝ)^2 * (m : ℝ)^2 :=
  system_norm _ _ r.kappa_nonneg r.kappa_bound

theorem rounded_close (h : 0 < r.beta) (hm : 1 ≤ m) :
    ‖(H p : Op n m g) - r.roundedHamiltonian h‖ ≤
    2710 * (r.records n : ℝ)^2 * (m : ℝ)^2 * unitError b := by
  rw [← r.coarse.exact_H]
  exact system_error (r.box_close h) r.table_close (unitError_pos b).le hm
    r.kappa_le r.kappa_error

def rounded : Op n m g :=
  if h : 0 < r.beta then evolve (r.roundedHamiltonian h) r.time.down else 1

theorem rounding_error (ht : 0 ≤ T) (hm : 1 ≤ m) :
    ‖evolve (H p : Op n m g) T - r.rounded‖ ≤ roundingBudget (r.records n) m T b := by
  have hu := unitError_pos b
  rw [rounded, roundingBudget]
  split
  next h =>
    apply (rounded_error (H_hermitian p).eq (r.rounded_adjoint h) ht _).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left (r.rounded_close h hm) ht)
      (mul_le_mul (r.time.abs_error ht) (r.rounded_norm h) (norm_nonneg _) (by positivity))).trans
    linarith [show 0 ≤ (r.records n : ℝ)^2 * (m : ℝ)^2 * unitError b by positivity]
  next h =>
    have hi : p.side⁻¹ ≤ 2 * unitError b := by
      linarith [(abs_le.mp r.beta_error).2]
    have hh : ‖(H p : Op n m g)‖ ≤
        148 * (r.records n : ℝ)^2 * (m : ℝ)^2 * p.side⁻¹ := r.coarse.physical_norm
    apply (identity_error (H_hermitian p).eq ht).trans
    apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hi
      (by positivity))) ht).trans
    linarith [show 0 ≤ (r.records n : ℝ)^2 * (m : ℝ)^2 * unitError b by positivity,
      show 0 ≤ T * (r.records n : ℝ)^2 * (m : ℝ)^2 * unitError b by positivity]

end ScalarSample

def roundingBits (C L : ℕ) := 18 + 6*C + 6*L

theorem nat_le_binary (k : ℕ) : (k : ℝ) ≤ 2^k := by
  exact_mod_cast (Nat.lt_two_pow_self (n := k)).le

theorem records_binary {C N L : ℕ} (hn : (n : ℝ) ≤ 2^L) (hN : N ≤ (2 + 3*C)*n) :
    (N : ℝ) ≤ 2^(2+3*C+L) := by
  have h : (N : ℝ) ≤ ((2 + 3 * C : ℕ) : ℝ) * n := by exact_mod_cast hN
  rw [pow_add]
  exact h.trans (mul_le_mul (nat_le_binary _) hn (Nat.cast_nonneg _) (by positivity))

theorem roundingBudget_le {ε : ℝ} {C N L : ℕ}
    (hn : (n : ℝ) ≤ 2^L) (hm : (m : ℝ) ≤ 2^L)
    (ht : 0 ≤ T) (ht' : 1 + T ≤ 2^L) (he : 0 < ε) (he' : 1/ε ≤ 2^L)
    (hN : N ≤ (2 + 3*C)*n) (hb : roundingBits C L ≤ b) :
    roundingBudget N m T b ≤ ε/4 := by
  have h : 4 * 2710 * (N : ℝ)^2 * (m : ℝ)^2 * (1+T) * (1/ε) ≤ (2:ℝ)^b := by
    calc
      _ ≤ (2:ℝ)^14 * (2^(2+3*C+L))^2 * (2^L)^2 * 2^L * 2^L := by
        have hnn := records_binary hn hN
        gcongr
        norm_num
      _ = (2:ℝ)^roundingBits C L := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        unfold roundingBits
        omega
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hb
  unfold roundingBudget unitError
  field_simp at h ⊢
  linarith

theorem ScalarSample.rounding_error_le {C : ℕ} {ε : ℝ} (r : ScalarSample p T b)
    (ha : p.Admissible n C) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ht : 0 ≤ T) (he : 0 < ε) (he' : ε ≤ 1)
    (hb : roundingBits C (budgetLog n m T ε) ≤ b) :
    ‖evolve (H p : Op n m g) T - r.rounded‖ ≤ ε / 4 := by
  obtain ⟨hn',hm',ht',he''⟩ := scale_bounds hn hm ht he he'
  exact (r.rounding_error ht hm).trans
    (roundingBudget_le hn' hm' ht ht' he he'' (r.records_bounds hn ha).2 hb)

end CoulombDynamics.Frame
