module

public import CoulombDynamics.Model.Lattice
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# The logarithmic scale and dyadic precision

The natural upper logarithm of the ceiling gives the same cutoff as
the ceiling of the real logarithm. We impose a fixed minimum of four.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Model

def logSize (n m : ℕ) (T ε : ℝ) : ℝ := 4 + (n : ℝ) * modes m * (1 + T) / ε

def budgetLog (n m : ℕ) (T ε : ℝ) : ℕ := max 4 (Nat.clog 2 ⌈logSize n m T ε⌉₊)

theorem budgetLog_le {n m b : ℕ} {T ε : ℝ} :
    budgetLog n m T ε ≤ b ↔ 4 ≤ b ∧ logSize n m T ε ≤ (2 : ℝ)^b := by
  rw [budgetLog, max_le_iff, Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.ceil_le]
  push_cast
  rfl

theorem budgetLog_min (n m : ℕ) (T ε : ℝ) : 4 ≤ budgetLog n m T ε :=
  le_max_left _ _

theorem logSize_bound (n m : ℕ) (T ε : ℝ) :
    logSize n m T ε ≤ (2 : ℝ)^budgetLog n m T ε :=
  (budgetLog_le.mp le_rfl).2

variable {n m : ℕ} {T ε : ℝ}

theorem logSize_pos (ht : 0 ≤ T) (he : 0 < ε) (n m : ℕ) : 0 < logSize n m T ε := by
  unfold logSize
  positivity

theorem budgetLog_eq (ht : 0 ≤ T) (he : 0 < ε) (n m : ℕ) :
    budgetLog n m T ε = max 4 ⌈Real.logb 2 (logSize n m T ε)⌉₊ := by
  have h (b : ℕ) : budgetLog n m T ε ≤ b ↔ max 4 ⌈Real.logb 2 (logSize n m T ε)⌉₊ ≤ b := by
    rw [budgetLog_le, max_le_iff, Nat.ceil_le, Real.logb_le_iff_le_rpow
      (by norm_num : (1:ℝ) < 2) (logSize_pos ht he _ _), Real.rpow_natCast]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem modes_lower (m : ℕ) : m^2 ≤ modes m := by
  unfold modes
  have h : 1 ≤ 2*m+1 := by omega
  calc
    _ ≤ (2*m+1)^2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ _ := Nat.pow_le_pow_right h (by decide)

theorem size_le (hn : 1 ≤ n) (_hm : 1 ≤ m) (ht : 0 ≤ T) (he : 0 < ε) (_he' : ε ≤ 1) :
    (n : ℝ) * (m : ℝ)^2 * (1+T) / ε ≤ (2 : ℝ)^budgetLog n m T ε := by
  apply le_trans _ (logSize_bound _ _ _ _)
  unfold logSize
  apply le_add_of_nonneg_of_le (by norm_num)
  gcongr
  exact_mod_cast modes_lower m

theorem scale_bounds (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 0 ≤ T) (he : 0 < ε) (he' : ε ≤ 1) :
    let B := (2 : ℝ)^budgetLog n m T ε
    (n : ℝ) ≤ B ∧ (m : ℝ) ≤ B ∧ 1+T ≤ B ∧ 1 / ε ≤ B := by
  have h := size_le hn hm ht he he'
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1:ℝ) ≤ (m : ℝ)^2 := one_le_pow₀ hm'
  have h2 : (1:ℝ) ≤ 1+T := le_add_of_nonneg_right ht
  have h3 : (1:ℝ) ≤ n * (m : ℝ)^2 := one_le_mul_of_one_le_of_one_le hn' h1
  have hu := (le_div_self (by positivity) he he').trans h
  refine ⟨?_,?_,?_,?_⟩
  · exact ((le_mul_of_one_le_right (Nat.cast_nonneg n) h1).trans
      (le_mul_of_one_le_right (by positivity) h2)).trans hu
  · exact ((le_self_pow₀ hm' (by decide : (2:ℕ) ≠ 0)).trans
      ((le_mul_of_one_le_left (by positivity) hn').trans
        (le_mul_of_one_le_right (by positivity) h2))).trans hu
  · exact (le_mul_of_one_le_left (by positivity) h3).trans hu
  · exact (div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le h3 h2) he.le).trans h

def gridValue (b : ℕ) (z : ℤ) : ℝ := (z : ℝ) / (2:ℝ)^b

def floorCode (b : ℕ) (x : ℝ) : ℤ := ⌊x * (2:ℝ)^b⌋

theorem floorCode_error (b : ℕ) (x : ℝ) :
    0 ≤ x - gridValue b (floorCode b x) ∧ x - gridValue b (floorCode b x) < 1 / (2:ℝ)^b := by
  have h : 0 < (2:ℝ)^b := by positivity
  rw [gridValue, floorCode, sub_nonneg, div_le_iff₀ h, sub_div' h.ne', div_lt_div_iff_of_pos_right h]
  exact ⟨Int.floor_le _, sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact Int.lt_floor_add_one _)⟩

end CoulombDynamics.Model
