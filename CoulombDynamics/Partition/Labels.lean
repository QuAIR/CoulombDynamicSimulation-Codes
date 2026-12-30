module

public import CoulombDynamics.Partition.Effects
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-!
# Active and idle labels

Use two label bits. Code zero selects the call, one and two are the different
idle labels, and the unused fourth code is completed by the identity.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open scoped Matrix Matrix.Norms.L2Operator

variable {ι κ μ L : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype L] [DecidableEq L]

/-- Stack a finite family of rectangular maps on mutually orthogonal labels. -/
def stack (A : L → Matrix κ ι ℂ) : Matrix (κ × L) ι ℂ :=
  Matrix.of fun x i => A x.2 x.1 i

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [DecidableEq L] in
theorem stack_gram (A B : L → Matrix κ ι ℂ) :
    (stack A)ᴴ * stack B = ∑ i, (A i)ᴴ * B i := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stack, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem blockDiagonal_stack (V : L → Matrix μ κ ℂ) (A : L → Matrix κ ι ℂ) :
    Matrix.blockDiagonal V * stack A = stack (fun i => V i * A i) := by
  ext ⟨x, i⟩ k
  simp [Matrix.mul_apply, Matrix.blockDiagonal_apply, stack, Fintype.sum_prod_type, ite_mul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem stack_sandwich (A B : L → Matrix κ ι ℂ) (V : L → Matrix κ κ ℂ) :
    (stack A)ᴴ * Matrix.blockDiagonal V * stack B = ∑ i, (A i)ᴴ * V i * B i := by
  rw [Matrix.mul_assoc, blockDiagonal_stack, stack_gram]
  simp only [Matrix.mul_assoc]

theorem blockDiagonal_gram (V : L → Matrix κ κ ℂ) (hv : ∀ i, (V i)ᴴ * V i = 1) :
    (Matrix.blockDiagonal V)ᴴ * Matrix.blockDiagonal V = 1 := by
  rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  simp_rw [hv]
  exact Matrix.blockDiagonal_one

theorem forwardShare_bounds (a : ℝ) (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) :
    1 / 2 ≤ forwardShare a ∧ forwardShare a ≤ 1 := by
  have h : 0 < 2 * a := by linarith
  rw [forwardShare, ← one_div, le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith

/-- For a single label, the input amplitude is the square root of its fraction. -/
def labelMap (E : Matrix κ ι ℂ) (p : ℝ) (k j : Fin 4) : Matrix κ ι ℂ :=
  if j = 0 then (Real.sqrt p : ℂ) • E
  else if j = k then (Real.sqrt (1 - p) : ℂ) • E else 0

/-- Data and signal embedding with active fraction `p` and idle code `k`. -/
def tagged (E : Matrix κ ι ℂ) (p : ℝ) (k : Fin 4) : Matrix (κ × Fin 4) ι ℂ :=
  stack (labelMap E p k)

/-- The controlled call, including its action on every idle code. -/
def controlled (W : Matrix κ κ ℂ) : Matrix (κ × Fin 4) (κ × Fin 4) ℂ :=
  Matrix.blockDiagonal fun j => if j = 0 then W else 1

/-- Project onto the unique active code. -/
def active (κ : Type*) [DecidableEq κ] : Matrix (κ × Fin 4) (κ × Fin 4) ℂ :=
  Matrix.blockDiagonal fun j => if j = 0 then 1 else 0

theorem controlled_unitary (W : Matrix κ κ ℂ) (hw : Wᴴ * W = 1) :
    (controlled W)ᴴ * controlled W = 1 := by
  apply blockDiagonal_gram
  intro i
  split <;> simp [hw]

omit [Fintype κ] in
theorem active_adjoint : (active κ)ᴴ = active κ := by
  rw [active, Matrix.blockDiagonal_conjTranspose]
  congr 1
  funext i
  split <;> simp

theorem active_square : active κ * active κ = active κ := by
  rw [active, ← Matrix.blockDiagonal_mul]
  congr 1
  funext i
  split <;> simp

theorem active_controlled (W : Matrix κ κ ℂ) :
    active κ * controlled W =
      Matrix.blockDiagonal (fun j : Fin 4 => if j = 0 then W else 0) := by
  rw [active, controlled, ← Matrix.blockDiagonal_mul]
  congr 1
  funext i
  split <;> simp

theorem controlled_preserves_active (W : Matrix κ κ ℂ) (hw : Wᴴ * W = 1) :
    (controlled W)ᴴ * active κ * controlled W = active κ := by
  rw [Matrix.mul_assoc, active_controlled, controlled, active, Matrix.blockDiagonal_conjTranspose,
    ← Matrix.blockDiagonal_mul]
  congr 1
  funext i
  split <;> simp [hw]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem sqrt_sandwich (E F : Matrix κ ι ℂ) (V : Matrix κ κ ℂ) (p : ℝ) (hp : 0 ≤ p) :
    ((Real.sqrt p : ℂ) • E)ᴴ * V * ((Real.sqrt p : ℂ) • F) =
      (p : ℂ) • (Eᴴ * V * F) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt hp]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem tag_sandwich (E F : Matrix κ ι ℂ) (V : Fin 4 → Matrix κ κ ℂ) (p : ℝ)
    (k l : Fin 4) (hk : k ≠ 0) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (tagged E p k)ᴴ * Matrix.blockDiagonal V * tagged F p l =
      (p : ℂ) • (Eᴴ * V 0 * F) +
      (if k = l then ((1 - p : ℝ) : ℂ) • (Eᴴ * V k * F) else 0) := by
  rw [tagged, tagged, stack_sandwich]
  have hterm (i : Fin 4) :
      (labelMap E p k i)ᴴ * V i * labelMap F p l i =
        (if i = 0 then (p : ℂ) • (Eᴴ * V 0 * F) else 0) +
        (if i = k then (if k = l then ((1 - p : ℝ) : ℂ) • (Eᴴ * V k * F) else 0) else 0) := by
    by_cases hi : i = 0
    · subst i
      simp only [labelMap, ite_true, ite_eq_right hk.symm, add_zero]
      exact sqrt_sandwich E F (V 0) p hp
    by_cases hik : i = k
    · subst i
      by_cases hkl : k = l
      · subst l
        simp only [labelMap, ite_true, ite_eq_right hk, zero_add]
        exact sqrt_sandwich E F (V k) (1 - p) (sub_nonneg.mpr hp')
      · simp [labelMap, hk, hkl]
    · simp [labelMap, hi, hik]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp

omit [Fintype ι] in
theorem tagged_gram (E : Matrix κ ι ℂ) (p : ℝ) (k : Fin 4)
    (he : Eᴴ * E = 1) (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : k ≠ 0) :
    (tagged E p k)ᴴ * tagged E p k = 1 := by
  have h := tag_sandwich E E 1 p k k hk hp hp'
  simp only [Matrix.blockDiagonal_one, Matrix.mul_one, Pi.one_apply, he, ite_true,
    Complex.ofReal_sub, Complex.ofReal_one] at h
  rw [h]
  module

omit [Fintype ι] in
theorem tagged_active (E : Matrix κ ι ℂ) (p : ℝ) (k : Fin 4)
    (he : Eᴴ * E = 1) (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : k ≠ 0) :
    effect (active κ) (tagged E p k) = (p : ℂ) • 1 := by
  rw [effect, active, tag_sandwich _ _ _ _ _ _ hk hp hp']
  simp [hk, he]

omit [Fintype ι] [DecidableEq ι] in
theorem tagged_overlap (W : Matrix κ κ ℂ) (E : Matrix κ ι ℂ)
    (M : Matrix ι ι ℂ) (a : ℝ) (ha : 1 / 2 ≤ a) (ha' : a ≤ 1)
    (hblock : Eᴴ * W * E = (a : ℂ) • M) :
    (tagged E (forwardShare a) 2)ᴴ * controlled W * tagged E (forwardShare a) 1 =
      (2 : ℂ)⁻¹ • M ∧
    (tagged E (forwardShare a) 2)ᴴ * active κ * (controlled W * tagged E (forwardShare a) 1) =
      (2 : ℂ)⁻¹ • M := by
  obtain ⟨hp, hp'⟩ := forwardShare_bounds a ha ha'
  have hp0 : 0 ≤ forwardShare a := by linarith
  have h : (forwardShare a : ℂ) * a = (2 : ℂ)⁻¹ := by
    have ha0 : a ≠ 0 := by linarith
    rw [forwardShare, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp
  rw [← Matrix.mul_assoc _ (controlled W), Matrix.mul_assoc _ (active κ), active_controlled]
  constructor
  · rw [controlled, tag_sandwich _ _ _ _ _ _ (by decide) hp0 hp']
    simp only [ite_true, ite_eq_right (show (2 : Fin 4) ≠ 1 by decide), add_zero, hblock, smul_smul, h]
  · rw [tag_sandwich _ _ _ _ _ _ (by decide) hp0 hp']
    simp only [ite_true, ite_eq_right (show (2 : Fin 4) ≠ 1 by decide), add_zero, hblock, smul_smul, h]

end CoulombDynamics.Partition
