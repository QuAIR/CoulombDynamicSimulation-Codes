module

public import CoulombDynamics.Partition.Reservations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Coherent interpolation and normalization

A signed combination is implemented by a single block diagonal selection.
Unused probability is split equally between two identity branches carrying
opposite phases. Both the interpolation label and the seed are signal.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open scoped Matrix Matrix.Norms.L2Operator

variable {ι κ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype J] [DecidableEq J]

/-- Product with the square-root amplitudes of the label law. -/
def prepare (E : Matrix κ ι ℂ) (p : J → ℝ) : Matrix (κ × J) ι ℂ :=
  stack (fun j => (Real.sqrt (p j) : ℂ) • E)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem prepare_select (E : Matrix κ ι ℂ) (p : J → ℝ) (W : J → Matrix κ κ ℂ)
    (hp : ∀ j, 0 ≤ p j) :
    (prepare E p)ᴴ * Matrix.blockDiagonal W * prepare E p =
      ∑ j, (p j : ℂ) • (Eᴴ * W j * E) := by
  rw [prepare, stack_sandwich]
  exact Finset.sum_congr rfl fun i _ => sqrt_sandwich _ _ _ _ (hp i)

omit [Fintype ι] in
theorem prepare_gram (E : Matrix κ ι ℂ) (p : J → ℝ)
    (he : Eᴴ * E = 1) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :
    (prepare E p)ᴴ * prepare E p = 1 := by
  have h := prepare_select E p 1 hp
  rw [Matrix.blockDiagonal_one, Matrix.mul_one] at h
  simp only [Pi.one_apply, Matrix.mul_one, he, ← Finset.sum_smul, ← Complex.ofReal_sum, hs,
    Complex.ofReal_one, one_smul] at h
  exact h

/-- Signal distribution including the two padding branches. -/
def selectLaw (d : J → ℝ) (a : ℝ) : J ⊕ Bool → ℝ
  | .inl i => a * |d i|
  | .inr _ => (1 - a * ∑ i, |d i|) / 2

omit [DecidableEq J] in
theorem selectLaw_nonneg (d : J → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hd : a * (∑ i, |d i|) ≤ 1) : ∀ i, 0 ≤ selectLaw d a i
  | .inl i => mul_nonneg ha (abs_nonneg _)
  | .inr _ => div_nonneg (sub_nonneg.mpr hd) (by norm_num)

omit [DecidableEq J] in
theorem selectLaw_sum (d : J → ℝ) (a : ℝ) : ∑ i, selectLaw d a i = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [selectLaw, ← Finset.mul_sum]
  ring

/-- The sign is applied coherently. Zero weights can use either sign. -/
def signedCall (d : J → ℝ) (W : J → Matrix κ κ ℂ) : J ⊕ Bool → Matrix κ κ ℂ
  | .inl i => if d i < 0 then -W i else W i
  | .inr b => if b then 1 else -1

omit [Fintype J] [DecidableEq J] in
theorem signedCall_unitary (d : J → ℝ) (W : J → Matrix κ κ ℂ)
    (hw : ∀ i, (W i)ᴴ * W i = 1) :
    ∀ j, (signedCall d W j)ᴴ * signedCall d W j = 1 := by
  rintro (i | b)
  · rw [signedCall]
    split <;> simp [hw]
  · cases b <;> simp [signedCall]

def selector (d : J → ℝ) (W : J → Matrix κ κ ℂ) :=
  Matrix.blockDiagonal (signedCall d W)

theorem selector_unitary (d : J → ℝ) (W : J → Matrix κ κ ℂ)
    (hw : ∀ i, (W i)ᴴ * W i = 1) : (selector d W)ᴴ * selector d W = 1 :=
  blockDiagonal_gram _ (signedCall_unitary d W hw)

omit [Fintype ι] [DecidableEq ι] in
theorem selector_block (E : Matrix κ ι ℂ) (d : J → ℝ) (W : J → Matrix κ κ ℂ)
    (a : ℝ) (ha : 0 ≤ a) (hd : a * (∑ i, |d i|) ≤ 1) :
    (prepare E (selectLaw d a))ᴴ * selector d W * prepare E (selectLaw d a) =
      (a : ℂ) • ∑ j, (d j : ℂ) • (Eᴴ * W j * E) := by
  rw [selector, prepare_select _ _ _ (selectLaw_nonneg d a ha hd), Fintype.sum_sum_type,
    Fintype.sum_bool]
  simp only [selectLaw, signedCall, ite_true, Bool.false_eq_true, ite_false,
    Matrix.mul_neg, Matrix.neg_mul, smul_neg, add_neg_cancel, add_zero, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d i < 0
  · rw [ite_eq_left h, abs_of_neg h, Matrix.mul_neg, Matrix.neg_mul, Complex.ofReal_mul,
      Complex.ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg, smul_smul]
  · rw [ite_eq_right h, abs_of_nonneg (not_lt.mp h), Complex.ofReal_mul, smul_smul]

/-- Inner-tree weights, in the actual finite index type used by the selector. -/
theorem inner_selector_fits {B K Q : ℕ} (hb : 2 ≤ B) (hk : 0 < K) (hq : 0 < Q) :
    amplitude Q * (∑ j : Fin K, |weight B (64 * Q) K j|) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => |weight B (64 * Q) K j|)]
  have ha : 0 ≤ amplitude Q := by unfold amplitude; positivity
  refine (mul_le_mul_of_nonneg_left (weight_variation hb (by omega) hk) ha).trans ?_
  rw [amplitude]
  push_cast
  field_simp
  linarith

/-- The outer selector uses amplitude one half. -/
theorem outer_selector_fits {B K : ℕ} (hb : 2 ≤ B) (hk : 0 < K) :
    (1 / 2 : ℝ) * (∑ j : Fin K, |weight B 64 K j|) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => |weight B 64 K j|)]
  refine (mul_le_mul_of_nonneg_left (weight_variation hb (by decide : 2 ≤ 64) hk)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
  norm_num

end CoulombDynamics.Partition
