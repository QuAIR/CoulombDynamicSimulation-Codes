module

public import CoulombDynamics.Workspace.Loop

/-!
# Little-endian words

All statements include width zero. Arithmetic is modulo the indicated
power of two, with a separate output for the final carry.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution
variable {w : ℕ}

def digits (w a : ℕ) : Word w :=
  finFunctionFinEquiv.symm ⟨a % 2^w, Nat.mod_lt _ (by positivity)⟩

@[simp] theorem value_digits (w a : ℕ) : value (digits w a) = a % 2^w := by
  simp [value, digits]

theorem value_lt (x : Word w) : value x < 2^w := (finFunctionFinEquiv x).isLt

@[simp] theorem digits_value (x : Word w) : digits w (value x) = x := by
  unfold digits
  simp only [Nat.mod_eq_of_lt (value_lt x)]
  exact finFunctionFinEquiv.symm_apply_apply x

theorem value_injective (w : ℕ) : Function.Injective (@value w) :=
  fun x y h => (digits_value x).symm.trans ((congrArg (digits w) h).trans (digits_value y))

theorem digit (a : ℕ) (i : Fin w) : (digits w a i).val = a / 2^i.val % 2 := by
  change a % 2^w / 2^i.val % 2 = _
  have h : 2^i.val * 2 ∣ (2:ℕ)^w := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow _ i.isLt
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h, Nat.mod_mul_right_div_self]

theorem digit_value (x : Word w) (i : Fin w) : (x i).val = value x / 2^i.val % 2 := by
  simpa only [digits_value] using digit (value x) i

@[simp] theorem value_binaryCode {a : ℕ} (x : Fin a) :
    value (binaryCode _ x) = x.val := by simp [binaryCode, value]

theorem value_eq_sum (x : Word w) : value x = ∑ i, (x i).val * 2^i.val :=
  finFunctionFinEquiv_apply x

@[simp] theorem value_zero (w : ℕ) : value (0 : Word w) = 0 := by
  simp [value_eq_sum]

@[simp] theorem digits_zero (w : ℕ) : digits w 0 = 0 := by
  apply value_injective
  simp

def low (x : Word w) (k : ℕ) := ∑ i : Fin w, if i.val < k then (x i).val * 2^i.val else 0

@[simp] theorem low_zero (x : Word w) : low x 0 = 0 := by simp [low]

@[simp] theorem low_full (x : Word w) : low x w = value x := by
  simp [low, value_eq_sum]

theorem low_succ (x : Word w) (i : Fin w) :
    low x (i.val+1) = low x i.val + (x i).val * 2^i.val := by
  have he (j : Fin w) :
      (if j.val < i.val+1 then (x j).val * 2^j.val else 0) =
        (if j.val < i.val then (x j).val * 2^j.val else 0) +
        (if i = j then (x i).val * 2^i.val else 0) := by
    by_cases h : i = j
    · subst j
      simp
    · have hn : j.val ≠ i.val := fun he => h (Fin.ext he.symm)
      have ht : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp [h, ht]
  simp only [low, he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem low_congr {x y : Word w} {k : ℕ} (h : ∀ j : Fin w, j.val < k → x j = y j) :
    low x k = low y k := by
  unfold low
  apply Finset.sum_congr rfl
  intro j _
  split
  · rw [h j ‹_›]
  · rfl

def complement (x : Word w) : Word w := fun i => x i + 1

theorem value_complement (x : Word w) : value (complement x) + value x + 1 = 2^w := by
  have aux (k : ℕ) (hk : k ≤ w) : low (complement x) k + low x k + 1 = 2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      let i : Fin w := ⟨k,hk⟩
      have h := ih (Nat.le_of_succ_le hk)
      have he : (complement x i).val + (x i).val = 1 := by
        unfold complement
        generalize x i = b
        fin_cases b <;> rfl
      have hf := congrArg (fun a => a * 2^k) he
      rw [add_mul, one_mul] at hf
      change low _ (i.val+1) + low _ (i.val+1) + 1 = 2^(i.val+1)
      rw [low_succ, low_succ, pow_succ]
      change low _ i.val + low _ i.val + 1 = 2^i.val at h
      change _ * 2^i.val + _ * 2^i.val = 2^i.val at hf
      omega
  simpa only [low_full] using aux w le_rfl

end CoulombDynamics.Workspace
