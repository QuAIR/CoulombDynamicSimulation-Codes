module

public import CoulombDynamics.Model.Precision
public import CoulombDynamics.Model.Scales

/-!
# Fixed polynomial overheads

An overhead is chosen before the problem sizes, accuracy and times.
Its argument is the logarithmic precision scale. Coefficients are
nonnegative integers and powers are finite natural numbers.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Model

inductive Overhead where
  | const (c : ℕ)
  | input
  | add (p q : Overhead)
  | mul (p q : Overhead)
  | power (p : Overhead) (k : ℕ)

namespace Overhead

def eval (j : ℕ) : Overhead → ℕ
  | .const c => c
  | .input => j
  | .add p q => eval j p + eval j q
  | .mul p q => eval j p * eval j q
  | .power p k => (eval j p)^k

instance : CoeFun Overhead (fun _ => ℕ → ℕ) := ⟨fun p j => eval j p⟩

@[simp] theorem const_apply (c j : ℕ) : const c j = c := rfl
@[simp] theorem input_apply (j : ℕ) : input j = j := rfl
@[simp] theorem add_apply (p q : Overhead) (j : ℕ) : add p q j = p j + q j := rfl
@[simp] theorem mul_apply (p q : Overhead) (j : ℕ) : mul p q j = p j * q j := rfl
@[simp] theorem power_apply (p : Overhead) (k j : ℕ) : power p k j = p j ^ k := rfl

theorem monotone (p : Overhead) : Monotone p := by
  intro x y h
  induction p with
  | const => exact le_rfl
  | input => exact h
  | add p q hp hq => exact Nat.add_le_add hp hq
  | mul p q hp hq => exact Nat.mul_le_mul hp hq
  | power p k hp => exact Nat.pow_le_pow_left hp k

/-- The finite bound entails the usual fixed-power interpretation
of polylogarithmic overhead. -/
theorem polynomial (p : Overhead) : ∃ C d : ℕ, ∀ j, p j ≤ C * (j+1)^d := by
  induction p with
  | const c => exact ⟨c,0,by simp⟩
  | input => exact ⟨1,1,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,d,ha⟩ := hp
    obtain ⟨b,e,hb⟩ := hq
    refine ⟨a+b,max d e,fun j => ?_⟩
    rw [add_apply,add_mul]
    exact Nat.add_le_add
      ((ha j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
      ((hb j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))
  | mul p q hp hq =>
    obtain ⟨a,d,ha⟩ := hp
    obtain ⟨b,e,hb⟩ := hq
    refine ⟨a*b,d+e,fun j => ?_⟩
    rw [mul_apply, pow_add, mul_mul_mul_comm]
    exact Nat.mul_le_mul (ha j) (hb j)
  | power p k hp =>
    obtain ⟨a,d,ha⟩ := hp
    exact ⟨a^k,d*k,fun j => by
      rw [power_apply, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (ha j) k⟩

end Overhead

/-- Inverse algorithmic time scale. -/
def rate (n m : ℕ) (P : Parameters) : ℝ := (n:ℝ) * min (n:ℝ) (P.cutoff m)

theorem rate_nonneg (n m : ℕ) (P : Parameters) : 0 ≤ rate n m P :=
  mul_nonneg (by positivity) (le_min (by positivity) (P.cutoff_nonneg m))

theorem rate_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (P : Parameters) : 0 < rate n m P :=
  mul_pos (by positivity) (lt_min (by positivity) (P.cutoff_pos hm))

def gateBound (a n m : ℕ) (P : Parameters) (t : ℝ) : ℝ :=
  (a:ℝ) * n * (1 + t * rate n m P)

def returnBound (a n m K : ℕ) (P : Parameters) (t : ℝ) : ℝ :=
  (a:ℝ) * n * ((K:ℝ) + t * rate n m P)

theorem gateBound_mono {a a' : ℕ} (ha : a ≤ a') {n m : ℕ} {P : Parameters} {t : ℝ}
    (ht : 0 ≤ t) : gateBound a n m P t ≤ gateBound a' n m P t := by
  have := rate_nonneg n m P
  unfold gateBound
  gcongr

theorem returnBound_add (a n m k : ℕ) (P : Parameters) (t h : ℝ) :
    returnBound a n m (k+1) P (h+t) = gateBound a n m P h + returnBound a n m k P t := by
  unfold returnBound gateBound
  push_cast
  ring

end CoulombDynamics.Execution
