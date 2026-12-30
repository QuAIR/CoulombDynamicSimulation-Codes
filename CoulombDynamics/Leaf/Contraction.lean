module

public import CoulombDynamics.Leaf.Polar

/-!
# Uniform accuracy of thresholded path weights

Replacing each reciprocal pi by a lower dyadic approximation is a
contraction. Its relative error accumulates at most linearly in the
number of physical transfers, even for zero amplitudes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model CoulombDynamics.Workspace
open CoulombDynamics.Uniform

namespace Polar

def contraction (s : ℕ) := (invPiSample s).down * Real.pi

theorem contraction_nonneg (s : ℕ) : 0 ≤ contraction s :=
  mul_nonneg (invPi_down s).1 Real.pi_pos.le

theorem contraction_le (s : ℕ) : contraction s ≤ 1 :=
  (le_div_iff₀ Real.pi_pos).mp (invPi_down s).2.1

theorem contraction_error (s : ℕ) : 1 - contraction s ≤ 8 * unitError s := by
  have h := mul_le_mul_of_nonneg_right (invPi_down s).2.2 Real.pi_pos.le
  rw [sub_mul,div_mul_cancel₀ _ Real.pi_pos.ne'] at h
  unfold contraction
  exact h.trans ((mul_le_mul_of_nonneg_left Real.pi_lt_four.le
    (mul_nonneg (by norm_num) (unitError_pos s).le)).trans_eq (by ring))

theorem contraction_pow (s j : ℕ) :
    1 - (contraction s)^j ≤ j * (8 * unitError s) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁ := mul_le_of_le_one_left (sub_nonneg.mpr (contraction_le s))
      (pow_le_one₀ (contraction_nonneg s) (contraction_le s) (n:=j))
    rw [pow_succ, Nat.cast_succ]
    linarith [contraction_error s]

def Models (a : Polar) (s k : ℕ) (x : ℂ) : Prop :=
  ∃ j ≤ k, a.value = (contraction s)^j • x

namespace Models

variable {a b : Polar} {s k l q Q : ℕ} {x y : ℂ}

theorem of_eq (h : a.value = x) : a.Models s k x := ⟨0,Nat.zero_le _,by simpa using h⟩

theorem mono (h : a.Models s k x) (hk : k ≤ l) : a.Models s l x :=
  let ⟨j,hj,he⟩ := h
  ⟨j,hj.trans hk,he⟩

theorem combine (ha : a.Models s k x) (hb : b.Models s l y) :
    (a.combine b).Models s (k+l) (x*y) := by
  obtain ⟨i,hi,he⟩ := ha
  obtain ⟨j,hj,hf⟩ := hb
  refine ⟨i+j,Nat.add_le_add hi hj,?_⟩
  rw [value_combine,he,hf,pow_add,Complex.real_smul,Complex.real_smul,Complex.real_smul,
    Complex.ofReal_mul]
  ring

theorem bound (ha : a.Models s k x) (hx : ‖x‖ ≤ 1) : ‖a.value‖ ≤ 1 := by
  obtain ⟨j,_,he⟩ := ha
  rw [he,norm_smul,Real.norm_of_nonneg (pow_nonneg (contraction_nonneg s) _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (contraction_nonneg s)
    (contraction_le s))).trans hx

theorem zero (ha : a.Models s k 0) : a.scale = 0 := by
  obtain ⟨_,_,he⟩ := ha
  apply abs_eq_zero.mp
  rw [← norm_value,he,smul_zero,norm_zero]

theorem error (ha : a.Models s k x) (hx : ‖x‖ ≤ 1) :
    ‖a.rounded s - x‖ ≤ (4+8*(k:ℝ))*unitError s := by
  have h := a.rounded_error s (ha.bound hx)
  obtain ⟨j,hj,he⟩ := ha
  have he' : a.value - x = ((contraction s)^j-1) • x := by rw [he,sub_smul,one_smul]
  have h₁ : ‖a.value - x‖ ≤ k*(8*unitError s) := by
    rw [he',norm_smul,Real.norm_eq_abs,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (contraction_nonneg s) (contraction_le s)))]
    exact (mul_le_of_le_one_right
      (sub_nonneg.mpr (pow_le_one₀ (contraction_nonneg s) (contraction_le s))) hx).trans
      ((contraction_pow s j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj)
        (mul_nonneg (by norm_num) (unitError_pos s).le)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ a.value _).trans
    ((add_le_add h h₁).trans_eq (by ring))

theorem accurate (ha : a.Models (Q+q+8) q x) (hx : ‖x‖ ≤ 1) :
    ‖a.rounded (Q+q+8)-x‖ ≤ unitError (Q+4) := by
  apply (ha.error hx).trans
  simp only [unitError,pow_add]
  field_simp
  linarith [order_binary q]

end Models
end Polar
end CoulombDynamics.Leaf
