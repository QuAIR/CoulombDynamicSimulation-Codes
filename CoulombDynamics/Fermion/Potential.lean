module

public import CoulombDynamics.Fermion.Grid
public import CoulombDynamics.Fermion.VectorBounds
public import CoulombDynamics.Model.Contraction
public import CoulombDynamics.Frame.Shell

/-!
# Singular potential restricted to narrow momentum packets

For low transfers use the sum of the absolute Fourier coefficients. For
high transfers the output basis states from a single input are orthogonal.
A column bound and the input support size then give a uniform estimate,
without assuming smoothness in position space.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator
open CoulombDynamics.Model (Record Lattice Momentum idx phase singleShift Parameters weight)
open CoulombDynamics.Frame (boxRadius)

namespace CoulombDynamics.Fermion

variable {m g W : ℕ}

abbrev OrbOp (m g : ℕ) := Matrix (Record m g) (Record m g) ℂ

/-- Convolution with an arbitrary transfer coefficient. -/
def convolution (c : Lattice → ℂ) : OrbOp m g :=
  ∑ a : Momentum (2*m), c (idx a) • singleShift (idx a)

theorem convolution_op_bound (c : Lattice → ℂ) :
    ‖(convolution c : OrbOp m g)‖ ≤ ∑ a : Momentum (2*m), ‖c (idx a)‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Model.singleShift_norm_le_one _)

theorem shift_col_orthogonal {v w : Lattice} (h : v ≠ w) (y : Record m g) :
    pair ((singleShift v).col y) ((singleShift w).col y) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  simp only [Matrix.col_apply, Model.singleShift_apply]
  split
  · rename_i hv
    split
    · rename_i hw
      exact (h (add_left_cancel (hv.2.symm.trans hw.2))).elim
    · simp
  · simp

theorem shift_col_mass (v : Lattice) (y : Record m g) :
    mass ((singleShift v).col y) ≤ 1 := by
  rw [← ampNorm_sq, ← mulVec_basis]
  have h := Matrix.l2_opNorm_mulVec (singleShift v) (basis y)
  have he : ampNorm (basis y) = 1 := ampNorm_of_mass (mass_of_pair (by simp))
  change ampNorm _ ≤ _ * ampNorm (basis y) at h
  rw [he, mul_one] at h
  exact (pow_le_pow_left₀ (ampNorm_nonneg _) (h.trans (Model.singleShift_norm_le_one v)) 2).trans_eq
    (one_pow _)

theorem convolution_col_bound (c : Lattice → ℂ) (y : Record m g) :
    mass ((convolution c).col y) ≤ ∑ a : Momentum (2*m), ‖c (idx a)‖ ^ 2 := by
  have he : (convolution c).col y =
      ∑ a : Momentum (2*m), c (idx a) • (singleShift (idx a)).col y := by
    ext
    simp [convolution, Matrix.sum_apply, Finset.sum_apply]
  rw [he, mass_sum_orthogonal]
  · refine Finset.sum_le_sum fun a _ => ?_
    rw [mass_smul]
    exact mul_le_of_le_one_right (sq_nonneg _) (shift_col_mass _ _)
  intro i j hij
  rw [pair_smul_left, pair_smul_right,
    shift_col_orthogonal ((Model.idx_injective _).ne hij)]
  simp

def potentialCoeff (p : Parameters) (y : Fin 3 → ℝ) (v : Lattice) : ℂ :=
  weight p v * phase v y

@[simp] theorem potentialCoeff_norm (p : Parameters) (y : Fin 3 → ℝ) (v : Lattice) :
    ‖potentialCoeff p y v‖ = weight p v := by
  rw [potentialCoeff, norm_mul, phase_unit, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Frame.weight_nonneg _ _)]

/-- Coulomb potential centered at a position in fractional coordinates. -/
def potential (p : Parameters) (y : Fin 3 → ℝ) : OrbOp m g := convolution (potentialCoeff p y)

def lowPotential (p : Parameters) (y : Fin 3 → ℝ) (W : ℕ) : OrbOp m g :=
  convolution (fun v => if boxRadius v ≤ W then potentialCoeff p y v else 0)

def highPotential (p : Parameters) (y : Fin 3 → ℝ) (W : ℕ) : OrbOp m g :=
  convolution (fun v => if W < boxRadius v then potentialCoeff p y v else 0)

theorem potential_split (p : Parameters) (y : Fin 3 → ℝ) (W : ℕ) :
    (potential p y : OrbOp m g) = lowPotential p y W + highPotential p y W := by
  simp only [potential, lowPotential, highPotential, convolution, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : boxRadius (idx a) ≤ W
  · simp [h, Nat.not_lt_of_le h]
  simp [h, Nat.lt_of_not_ge h]

theorem lowPotential_op (p : Parameters) (y : Fin 3 → ℝ) (W : ℕ) :
    ‖(lowPotential p y W : OrbOp m g)‖ ≤ 26 * W / p.side := by
  refine (convolution_op_bound _).trans ?_
  simpa [apply_ite norm] using Frame.weight_low_le p (2*m) W

theorem highPotential_col (p : Parameters) (y : Fin 3 → ℝ) (hW : 0 < W) (x : Record m g) :
    mass ((highPotential p y W).col x) ≤ 26 / (W * p.side ^ 2) := by
  refine (convolution_col_bound _ _).trans ?_
  simpa [apply_ite norm, ite_pow] using Frame.weight_high_sq_le p (2*m) W hW

/-- The support promise used below holds for each constant packet, each
two-packet superposition, and each spectator plane wave. -/
def Narrow (W : ℕ) (v : Record m g → ℂ) : Prop :=
  ∃ s : Finset (Record m g), s.card ≤ 2 * W ^ 3 ∧ ∀ i, i ∉ s → v i = 0

theorem Narrow.l1 {v : Record m g → ℂ} (h : Narrow W v) (hv : mass v = 1) :
    (∑ i, ‖v i‖) ^ 2 ≤ 2 * (W : ℝ) ^ 3 := by
  obtain ⟨s, hs, h⟩ := h
  refine (support_l1_sq v s h).trans ?_
  rw [hv, mul_one]
  exact_mod_cast hs

theorem Narrow.high_norm {v : Record m g → ℂ} (h : Narrow W v) (hv : mass v = 1)
    (p : Parameters) (y : Fin 3 → ℝ) (hW : 0 < W) :
    ampNorm (highPotential p y W *ᵥ v) ≤ 8 * W / p.side := by
  have hl := p.side_pos
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hc (x : Record m g) : ampNorm ((highPotential p y W).col x) ≤
      Real.sqrt (26 / (W * p.side ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    rw [ampNorm_sq]
    exact highPotential_col _ _ hW _
  refine (col_bound_apply _ hc _).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right (h.l1 hv) (by positivity)).trans ?_
  field_simp
  norm_num

theorem Narrow.potential_norm {v : Record m g → ℂ} (h : Narrow W v) (hv : mass v = 1)
    (p : Parameters) (y : Fin 3 → ℝ) (hW : 0 < W) :
    ampNorm (potential p y *ᵥ v) ≤ 34 * W / p.side := by
  rw [potential_split p y W, add_mulVec]
  have hb : ampNorm (lowPotential p y W *ᵥ v) ≤ 26 * W / p.side := by
    refine (Matrix.l2_opNorm_mulVec _ _).trans ?_
    change _ * ampNorm v ≤ _
    rw [ampNorm_of_mass hv, mul_one]
    exact lowPotential_op _ _ _
  refine (ampNorm_add_le _ _).trans ((add_le_add hb (h.high_norm hv p y hW)).trans_eq ?_)
  ring

end CoulombDynamics.Fermion
