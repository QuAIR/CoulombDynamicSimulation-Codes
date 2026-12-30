module

public import CoulombDynamics.Leaf.Sorting

/-!
# Exact interpolation of the sorted Dyson terms

Conditioning on the number of samples in the last cell yields the
Taylor coefficients on that cell. The recursion proves the defining
integral identity, including coincidences among sampled indices.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


namespace Grid

def coefficient (k : ℕ) (t : ℝ) := t^k / (k.factorial : ℝ)

@[simp] theorem coefficient_zero (t : ℝ) : coefficient 0 t = 1 := by simp [coefficient]

@[simp] theorem coefficient_at_zero (k : ℕ) : coefficient (k+1) 0 = 0 := by simp [coefficient]

theorem coefficient_nonnegative (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ coefficient k t := by
  unfold coefficient
  positivity

theorem coefficient_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : coefficient k t ≤ t^k :=
  div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)

theorem coefficient_mul {i k : ℕ} (h : i ≤ k) (t : ℝ) :
    coefficient i t * coefficient (k-i) t = coefficient k t * k.choose i := by
  have hc : (k.choose i : ℝ) * i.factorial * (k-i).factorial = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  unfold coefficient
  rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le h]
  field_simp
  nlinarith [congrArg (fun x => t^k*x) hc]


theorem coefficient_derivative (k : ℕ) (t : ℝ) :
    HasDerivAt (coefficient (k+1)) (coefficient k t) t := by
  have h := (hasDerivAt_pow (k+1) t).div_const (((k+1).factorial : ℕ) : ℝ)
  unfold coefficient
  convert h using 1
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ℕ → Matrix ι ι ℂ)
  (h : ℝ) (N k : ℕ)

def term : Matrix ι ι ℂ := coefficient k h • wordSum G N k

def cell (s : ℝ) : Matrix ι ι ℂ :=
  ∑ i ∈ Finset.range (k+1), coefficient i s • ((G N)^i * term G h N (k-i))

@[simp] theorem term_zero : term G h N 0 = 1 := by simp [term]

@[simp] theorem cell_zero (s : ℝ) : cell G h N 0 s = 1 := by simp [cell]

@[simp] theorem term_empty : term G h 0 (k+1) = 0 := by
  simp [term, wordSum, draw]

theorem cell_left : cell G h N k 0 = term G h N k := by
  rw [cell, Finset.sum_range_succ']
  simp

theorem cell_right : cell G h N k h = term G h (N+1) k := by
  rw [cell, term, wordSum_succ, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [term, Matrix.mul_smul, smul_smul, coefficient_mul hle,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

theorem cell_deriv (s : ℝ) :
    HasDerivAt (cell G h N (k+1)) (G N * cell G h N k s) s := by
  let X (i : ℕ) := (G N)^(i+1) * term G h N (k-i)
  have hd := HasDerivAt.fun_sum (u := Finset.range (k+1))
    (A := fun i s => coefficient (i+1) s • X i)
    (A' := fun i => coefficient i s • X i)
    (fun i _ => (coefficient_derivative i s).smul_const (X i))
  have hf : cell G h N (k+1) = fun s =>
      (∑ i ∈ Finset.range (k+1), coefficient (i+1) s • X i) + term G h N (k+1) := by
    funext u
    rw [cell, Finset.sum_range_succ']
    simp [X]
  rw [hf]
  convert hd.add_const (term G h N (k+1)) using 1
  rw [cell, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← pow_succ']

theorem cell_continuous : Continuous (cell G h N k) := by
  cases k with
  | zero => simp only [show cell G h N 0 = fun _ => 1 by ext; simp]; exact continuous_const
  | succ k => exact continuous_iff_continuousAt.mpr fun s => (cell_deriv G h N k s).continuousAt

/-- The sorted word average has exactly the integral recursion of a
piecewise constant generator on each cell. -/
theorem term_integral :
    term G h (N+1) (k+1) = term G h N (k+1) +
      ∫ s in (0 : ℝ)..h, G N * cell G h N k s := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := cell G h N (k+1)) (f' := fun s => G N * cell G h N k s)
    (a := 0) (b := h) (fun s _ => cell_deriv G h N k s)
    ((continuous_const.mul (cell_continuous G h N k)).intervalIntegrable _ _)
  rw [hi, cell_left, cell_right]
  abel

end Grid
end CoulombDynamics.Leaf
