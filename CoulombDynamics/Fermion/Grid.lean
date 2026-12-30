module

public import CoulombDynamics.Model.Physics
public import CoulombDynamics.Model.Single
public import CoulombDynamics.Fermion.TwoRecord
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.FieldSimp

/-!
# Exact finite position frame

The position representation needed by the conditional response estimate
can be evaluated on a finite grid. Each Fourier exponent occurring in the
two-particle kernel is at most four cutoffs in each coordinate. The extra
grid point rules out aliasing, with no change to the Hamiltonian.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate
open CoulombDynamics.Model (Record Lattice Momentum idx phase singleShift)

namespace CoulombDynamics.Fermion

variable {d m g : ℕ}

/-- One-dimensional Fourier character. -/
def rootPhase (k : ℤ) (a : Fin d) : ℂ :=
  Complex.exp ((-2 * Real.pi * Complex.I) * (k * ((a.val : ℂ) / d)))

theorem rootPhase_sum (k : ℤ) (hk : k ≠ 0) (hd : k.natAbs < d) :
    ∑ a : Fin d, rootPhase k a = 0 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  let z : ℂ := (-(k : ℂ) / d) * (2 * Real.pi * Complex.I)
  have hne : Complex.exp z ≠ 1 := by
    intro h
    obtain ⟨t, ht⟩ := Complex.exp_eq_one_iff.mp h
    have hπ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have he : -(k : ℂ) / d = t := mul_right_cancel₀ hπ ht
    have he' : (k : ℂ) = d * (-(t : ℂ)) := by
      rw [div_eq_iff hd'] at he
      linear_combination -he
    have hdv : (d : ℤ) ∣ k := ⟨-t, by exact_mod_cast he'⟩
    have hf := Int.natAbs_le_of_dvd_ne_zero hdv hk
    omega
  have hp : (Complex.exp z) ^ d = 1 := by
    rw [← Complex.exp_natCast_mul]
    convert Complex.exp_int_mul_two_pi_mul_I (-k) using 2
    unfold z
    push_cast
    field_simp
  have hz (a : Fin d) : rootPhase k a = (Complex.exp z) ^ a.val := by
    rw [rootPhase, ← Complex.exp_natCast_mul]
    congr 1
    unfold z
    ring
  simp_rw [hz]
  rw [Fin.sum_univ_eq_sum_range (fun a => Complex.exp z ^ a)]
  exact (mul_eq_zero.mp ((geom_sum_mul (Complex.exp z) d).trans
    (sub_eq_zero.mpr hp))).resolve_right (sub_ne_zero.mpr hne)

@[simp] theorem phase_zero (y : Fin 3 → ℝ) : phase 0 y = 1 := by simp [phase]

theorem phase_add (v w : Lattice) (y : Fin 3 → ℝ) :
    phase (v + w) y = phase v y * phase w y := by
  simp [phase, add_mul, Finset.sum_add_distrib, mul_add, Complex.exp_add]

theorem phase_unit (v : Lattice) (y : Fin 3 → ℝ) : ‖phase v y‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

/-- Triple of grid indices. -/
abbrev Grid (d : ℕ) := Fin 3 → Fin d

def gridPoint (a : Grid d) (i : Fin 3) : ℝ := (a i).val / (d : ℝ)

theorem phase_gridPoint (v : Lattice) (a : Grid d) :
    phase v (gridPoint a) = ∏ i, rootPhase (v i) (a i) := by
  simp [phase, gridPoint, rootPhase, Complex.ofReal_sum, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib, Complex.exp_sum]

theorem phase_grid_sum (v : Lattice) (hv : ∀ i, (v i).natAbs < d) :
    ∑ a : Grid d, phase v (gridPoint a) = if v = 0 then (Fintype.card (Grid d) : ℂ) else 0 := by
  by_cases h : v = 0
  · simp [h]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  simp only [phase_gridPoint, ite_eq_right h]
  rw [← Fintype.prod_sum (fun j a => rootPhase (v j) (d := d) a)]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (rootPhase_sum _ hi (hv i))

/-- Divide by the square root of the number of spatial grid points. -/
def gridScale (d : ℕ) : ℂ := (Real.sqrt (Fintype.card (Grid d)) : ℂ)⁻¹

theorem gridScale_norm {d : ℕ} (h : 0 < d) :
    gridScale d * conj (gridScale d) * (Fintype.card (Grid d) : ℂ) = 1 := by
  let : NeZero d := ⟨h.ne'⟩
  have hc : (Fintype.card (Grid d) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [gridScale, map_inv₀, Complex.conj_ofReal, ← sq, inv_pow,
    ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast,
    inv_mul_cancel₀ hc]

/-- The finite position-and-spin frame on the one-particle momentum cube. -/
def positionFrame (m g : ℕ) (a : Grid (4*m+1) × Fin g) (x : Record m g) : ℂ :=
  if x.2 = a.2 then gridScale (4*m+1) * phase (idx x.1) (gridPoint a.1) else 0

theorem positionFrame_spins (a : Grid (4*m+1)) (x y : Record m g) :
    ∑ s : Fin g, positionFrame m g (a,s) x * conj (positionFrame m g (a,s) y) =
      if x.2 = y.2 then
        gridScale (4*m+1) * conj (gridScale (4*m+1)) *
          phase (idx x.1 + -idx y.1) (gridPoint a)
      else 0 := by
  rw [Finset.sum_eq_single x.2]
  · by_cases h : x.2 = y.2
    · simp [positionFrame, h, phase_add, Model.phase_neg, mul_assoc, mul_comm, mul_left_comm]
    simp [positionFrame, h, Ne.symm h]
  · intro s _ hs
    simp [positionFrame, Ne.symm hs]
  · simp

theorem phase_frame_coeff (v : Lattice) (hv : ∀ i, (v i).natAbs ≤ 2*m) (x y : Record m g) :
    ∑ a : Grid (4*m+1) × Fin g, phase v (gridPoint a.1) *
      (positionFrame m g a x * conj (positionFrame m g a y)) =
        singleShift (-v) x y := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, positionFrame_spins, Model.singleShift_apply]
  by_cases hs : x.2 = y.2
  · simp only [hs, true_and, ite_true]
    have hb (i : Fin 3) : ((v + (idx x.1 + -idx y.1)) i).natAbs < 4*m+1 := by
      have hlo := Model.idx_lower x.1 i
      have hhi := Model.idx_upper x.1 i
      have hlo' := Model.idx_lower y.1 i
      have hhi' := Model.idx_upper y.1 i
      have h := hv i
      simp only [Pi.add_apply, Pi.neg_apply]
      omega
    have he : v + (idx x.1 + -idx y.1) = 0 ↔ idx x.1 = idx y.1 + -v := by
      rw [← add_assoc, ← sub_eq_add_neg, sub_eq_zero, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm v]
    simp_rw [mul_left_comm (phase v _)
      (gridScale (4*m+1) * conj (gridScale (4*m+1))), ← phase_add]
    rw [← Finset.mul_sum, phase_grid_sum _ hb]
    simp only [he]
    split
    · exact gridScale_norm (by omega)
    · simp
  simp [hs]

theorem phase_frame_operator (v : Lattice) (hv : ∀ i, (v i).natAbs ≤ 2*m) :
    ∑ a : Grid (4*m+1) × Fin g,
      phase v (gridPoint a.1) • outer (positionFrame m g a) (positionFrame m g a) =
      (singleShift (-v) : Matrix (Record m g) (Record m g) ℂ) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outer_apply]
  exact phase_frame_coeff v hv _ _

theorem isFrame_positionFrame (m g : ℕ) : IsFrame (positionFrame m g) := by
  have h := phase_frame_operator (m := m) (g := g) 0 (by simp)
  simp only [phase_zero, one_smul, neg_zero] at h
  unfold IsFrame
  rw [h]
  ext x y
  simp only [Model.singleShift_apply, add_zero, Matrix.one_apply,
    (Model.idx_injective m).eq_iff, Prod.ext_iff, and_comm]

end CoulombDynamics.Fermion
