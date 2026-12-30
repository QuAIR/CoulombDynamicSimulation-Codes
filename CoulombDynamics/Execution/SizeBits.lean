module

public import CoulombDynamics.Execution.Polynomial

/-!
# Linear-size binary counters for fixed overheads
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution.Overhead

open Model

/-- An explicit coefficient for the binary length, obtained by recursion
on the fixed polynomial. Constants only pay for their binary description. -/
def slope : Overhead → ℕ
  | .const n => Nat.clog 2 n
  | .input => 1
  | .add p q => max p.slope q.slope + 1
  | .mul p q => p.slope + q.slope
  | .power p k => p.slope * k

theorem bits (p : Overhead) (j : ℕ) (hj : 1 ≤ j) :
    p j ≤ 2^(p.slope*j) := by
  induction p with
  | const n =>
    exact (Nat.le_pow_clog (b:=2) (by decide) n).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hj))
  | input =>
    rw [slope,one_mul,input_apply]
    exact (Nat.lt_two_pow_self (n:=j)).le
  | add p q hp hq =>
    let k := max p.slope q.slope
    have h₁ : p j ≤ 2^(k*j) :=
      hp.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right j (le_max_left _ _)))
    have h₂ : q j ≤ 2^(k*j) :=
      hq.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right j (le_max_right _ _)))
    rw [add_apply,slope,add_mul,one_mul,pow_add]
    exact (Nat.add_le_add h₁ h₂).trans (by
      rw [← Nat.mul_two]
      exact Nat.mul_le_mul_left _ (by
        simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hj))
  | mul p q hp hq =>
    rw [mul_apply,slope,add_mul,pow_add]
    exact Nat.mul_le_mul hp hq
  | power p k hp =>
    rw [power_apply,slope,Nat.mul_right_comm,pow_mul]
    exact Nat.pow_le_pow_left hp k

theorem bits_real (p : Overhead) (j : ℕ) (hj : 1 ≤ j) :
    (p j : ℝ) ≤ 2^(p.slope*j) := by
  exact_mod_cast p.bits j hj

end CoulombDynamics.Execution.Overhead
