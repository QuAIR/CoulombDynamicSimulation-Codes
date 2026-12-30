module

public import CoulombDynamics.Partition.ExtentProgram

/-!
# Integer expressions for the width-table generator

Only the common height bound fixes the size of the power loop.
All bases, exponents and row addresses are read from registers.
-/

@[expose] public section

namespace CoulombDynamics.Partition.WidthCache.Generator

open CoulombDynamics.Uniform.Machine

abbrev Reg := Fin 5
abbrev Term := Expr Reg

def plus (a b : Term) : Term := .binary .add a b
def minus (a b : Term) : Term := .binary .sub a b
def times (a b : Term) : Term := .binary .mul a b
def quo (a b : Term) : Term := .binary .div a b
def rem (a b : Term) : Term := .binary .mod a b

def smaller (a b : Term) : Term := minus a (minus a b)
def larger (a b : Term) : Term := plus a (minus b a)
def roundedUp (a b : Term) : Term := quo (minus (plus a b) (.lit 1)) b

def power (a b : Term) : ℕ → Term
  | 0 => .lit 1
  | n+1 => times (power a b n) (.select (.binary .lt (.lit n) b) a (.lit 1))

variable (x : Reg → ℕ) (a b : Term) (n : ℕ)

theorem add_eq : (plus a b).eval x = a.eval x + b.eval x := rfl
theorem sub_eq : (minus a b).eval x = a.eval x - b.eval x := rfl
theorem mul_eq : (times a b).eval x = a.eval x * b.eval x := rfl
theorem div_eq : (quo a b).eval x = a.eval x / b.eval x := rfl
theorem mod_eq : (rem a b).eval x = a.eval x % b.eval x := rfl

theorem smaller_eq : (smaller a b).eval x = min (a.eval x) (b.eval x) := by
  rw [smaller,sub_eq,sub_eq]
  omega

theorem larger_eq : (larger a b).eval x = max (a.eval x) (b.eval x) := by
  rw [larger,add_eq,sub_eq]
  omega

theorem roundedUp_eq : (roundedUp a b).eval x = a.eval x ⌈/⌉ b.eval x := by
  rw [roundedUp,div_eq,sub_eq,add_eq,Nat.ceilDiv_eq_add_pred_div]
  rfl

theorem power_eq : (power a b n).eval x = (a.eval x) ^ min n (b.eval x) := by
  induction n with
  | zero => simp [power,Expr.eval]
  | succ n ih =>
    rw [power,mul_eq,ih]
    by_cases h : n < b.eval x
    · rw [min_eq_left h.le,min_eq_left h,pow_succ]
      simp [Expr.eval,Op.eval,h]
    rw [min_eq_right (by omega : b.eval x ≤ n),min_eq_right (by omega : b.eval x ≤ n+1)]
    simp [Expr.eval,Op.eval,h]

theorem power_size :
    (power a b n).size ≤ 2 + n * (n + b.size + a.size + 7) := by
  induction n with
  | zero => simp only [power,Nat.zero_mul,Nat.add_zero]; decide
  | succ n ih =>
    have hi : Nat.clog 2 (n+1) ≤ n+1 := lit_size Nat.lt_two_pow_self.le
    simp only [power,times,Expr.size,show Nat.clog 2 (1+1) = 1 by decide]
    rw [Nat.succ_mul]
    have ht : n*(n+b.size+a.size+7) ≤ n*(n+1+b.size+a.size+7) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end CoulombDynamics.Partition.WidthCache.Generator
