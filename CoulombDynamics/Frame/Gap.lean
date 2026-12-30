module

public import Mathlib

/-!
# Kinetic gaps and coupling-degree cancellation

The kinetic eigenvalues are a single real-valued table, which can be rounded before
this construction. Both multipliers use this table. In particular, they do not need
a stability assumption about the location of a gap relative to the cutoff.

Chain indices are zero-based: `chain E D V j` is the paper's `F_{j+1}`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped ComplexConjugate

variable {ι : Type*}

/-- The kinetic Hamiltonian in its momentum basis. -/
def kinetic [DecidableEq ι] (E : ι → ℝ) : Matrix ι ι ℂ :=
  diagonal fun i => (E i : ℂ)

/-- Keep the closed window of width `D²` in either direction. -/
def low (E : ι → ℝ) (D : ℝ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if |E i - E j| ≤ D ^ 2 then X i j else 0

/-- Signed inverse outside the closed window. -/
def invGap (E : ι → ℝ) (D : ℝ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if |E i - E j| ≤ D ^ 2 then 0 else X i j / (↑(E i - E j) : ℂ)

variable (E : ι → ℝ) (D : ℝ) (X Y : Matrix ι ι ℂ)

theorem low_apply (i j : ι) :
    low E D X i j = if |E i - E j| ≤ D ^ 2 then X i j else 0 := rfl

theorem invGap_apply (i j : ι) :
    invGap E D X i j =
      if |E i - E j| ≤ D ^ 2 then 0 else X i j / (↑(E i - E j) : ℂ) := rfl

theorem closed_boundary {i j : ι} (h : |E i - E j| = D ^ 2) :
    low E D X i j = X i j ∧ invGap E D X i j = 0 := by
  simp [low_apply, invGap_apply, h]

@[simp] theorem low_self (i : ι) : low E D X i i = X i i := by
  simp [low_apply, sq_nonneg]

@[simp] theorem invGap_self (i : ι) : invGap E D X i i = 0 := by
  simp [invGap_apply, sq_nonneg]

theorem low_add : low E D (X + Y) = low E D X + low E D Y := by
  ext i j
  by_cases h : |E i - E j| ≤ D ^ 2 <;> simp [low_apply, h]

theorem invGap_add : invGap E D (X + Y) = invGap E D X + invGap E D Y := by
  ext i j
  by_cases h : |E i - E j| ≤ D ^ 2 <;> simp [invGap_apply, h, add_div]

@[simp] theorem low_low : low E D (low E D X) = low E D X := by
  ext i j
  by_cases h : |E i - E j| ≤ D ^ 2 <;> simp [low_apply, h]

@[simp] theorem low_invGap : low E D (invGap E D X) = 0 := by
  ext i j
  by_cases h : |E i - E j| ≤ D ^ 2 <;> simp [low_apply, invGap_apply, h]

@[simp] theorem invGap_low : invGap E D (low E D X) = 0 := by
  ext i j
  by_cases h : |E i - E j| ≤ D ^ 2 <;> simp [low_apply, invGap_apply, h]

theorem low_adjoint : (low E D X)ᴴ = low E D Xᴴ := by
  ext i j
  simp only [conjTranspose_apply, low_apply, abs_sub_comm (E j) (E i)]
  split <;> simp

theorem invGap_adjoint : (invGap E D X)ᴴ = -invGap E D Xᴴ := by
  ext i j
  simp only [conjTranspose_apply, invGap_apply, Matrix.neg_apply, abs_sub_comm (E j) (E i)]
  split
  · simp
  · simp
    rw [← neg_sub (↑(E i) : ℂ) (↑(E j) : ℂ), div_neg]

variable [Fintype ι]

/-- Matrix commutator in the order used for the frame generator. -/
def bracket (A B : Matrix ι ι ℂ) := A * B - B * A

theorem bracket_add_left (Z : Matrix ι ι ℂ) :
    bracket (X + Y) Z = bracket X Z + bracket Y Z := by
  unfold bracket
  rw [add_mul, mul_add]
  abel

theorem bracket_add_right (Z : Matrix ι ι ℂ) :
    bracket Z (X + Y) = bracket Z X + bracket Z Y := by
  unfold bracket
  rw [add_mul, mul_add]
  abel

theorem bracket_smul_left (a : ℂ) :
    bracket (a • X) Y = a • bracket X Y := by
  simp [bracket, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem bracket_smul_right (a : ℂ) :
    bracket X (a • Y) = a • bracket X Y := by
  simp [bracket, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem bracket_flip : bracket X Y = -bracket Y X := by
  simp [bracket]

theorem bracket_adjoint : (bracket X Y)ᴴ = bracket Yᴴ Xᴴ := by
  simp [bracket]

theorem bracket_kinetic_apply [DecidableEq ι] (i j : ι) :
    bracket (kinetic E) X i j = (↑(E i - E j) : ℂ) * X i j := by
  simp [bracket, kinetic, diagonal_mul, mul_diagonal]
  ring

/-- Only the high-gap part is inverted. Equal energies never contribute an inverse. -/
theorem kinetic_invGap [DecidableEq ι] :
    bracket (kinetic E) (invGap E D X) = X - low E D X := by
  ext i j
  rw [bracket_kinetic_apply, Matrix.sub_apply, low_apply, invGap_apply]
  by_cases h : |E i - E j| ≤ D ^ 2
  · simp [h]
  · have hn : E i - E j ≠ 0 := fun hz => h (by rw [hz, abs_zero]; exact sq_nonneg D)
    have hc : (↑(E i - E j) : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [ite_eq_right h, ite_eq_right h, sub_zero, mul_div_cancel₀ _ hc]

omit [Fintype ι] in
/-- The two filtered families inherit electron permutations that preserve energy. -/
theorem filters_reindex (p : Equiv.Perm ι) (hp : ∀ i, E (p i) = E i) :
    low E D (X.submatrix p p) = (low E D X).submatrix p p ∧
    invGap E D (X.submatrix p p) = (invGap E D X).submatrix p p := by
  constructor <;> ext i j <;> simp [low_apply, invGap_apply, hp]

/-- Successive degree coefficients before selecting gaps. -/
def chain (V : Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => V
  | j + 1 => bracket (invGap E D (chain V j)) V

variable (V : Matrix ι ι ℂ)

@[simp] theorem chain_zero : chain E D V 0 = V := rfl

theorem chain_succ (j : ℕ) :
    chain E D V (j + 1) = bracket (invGap E D (chain E D V j)) V := rfl

theorem chain_adjoint (hV : Vᴴ = V) (j : ℕ) : (chain E D V j)ᴴ = chain E D V j := by
  induction j with
  | zero => exact hV
  | succ j ih =>
    rw [chain_succ, bracket_adjoint, hV, invGap_adjoint, ih]
    simp [bracket]
    abel

/-- A finite polynomial of skew-adjoint matrices for real coupling `z`. -/
def generator (p : ℕ) (z : ℝ) : Matrix ι ι ℂ :=
  ∑ j ∈ Finset.range p, ((z : ℂ) ^ j) • invGap E D (chain E D V j)

/-- The low-pass part of the conjugated derivative, before integrating. -/
def retained (p : ℕ) (z : ℝ) : Matrix ι ι ℂ :=
  ∑ j ∈ Finset.range p, ((z : ℂ) ^ j) • low E D (chain E D V j)

theorem generator_adjoint (hV : Vᴴ = V) (p : ℕ) (z : ℝ) :
    (generator E D V p z)ᴴ = -generator E D V p z := by
  simp [generator, Matrix.conjTranspose_sum, invGap_adjoint, chain_adjoint E D V hV,
    Finset.sum_neg_distrib]

theorem retained_adjoint (hV : Vᴴ = V) (p : ℕ) (z : ℝ) :
    (retained E D V p z)ᴴ = retained E D V p z := by
  simp [retained, Matrix.conjTranspose_sum, low_adjoint, chain_adjoint E D V hV]

/-- The final chain has no terminal low-pass filter. This cancellation holds
also when a rounded kinetic coefficient puts a gap exactly on the boundary. -/
theorem telescope [DecidableEq ι] (p : ℕ) (z : ℝ) :
    V + bracket (generator E D V p z) (kinetic E + (z : ℂ) • V) =
      retained E D V p z + ((z : ℂ) ^ p) • chain E D V p := by
  induction p with
  | zero => simp [generator, retained, bracket]
  | succ p ih =>
    have hK : bracket (invGap E D (chain E D V p)) (kinetic E) =
        -(chain E D V p - low E D (chain E D V p)) := by
      rw [bracket_flip, kinetic_invGap]
    simp only [generator, retained, Finset.sum_range_succ] at ih ⊢
    rw [bracket_add_left, ← add_assoc, ih, bracket_smul_left, bracket_add_right, hK,
      bracket_smul_right, ← chain_succ, smul_add, smul_neg, smul_sub, smul_smul, pow_succ]
    abel

end CoulombDynamics.Frame
