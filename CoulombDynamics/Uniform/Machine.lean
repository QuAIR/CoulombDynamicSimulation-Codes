module

public import CoulombDynamics.Execution.Polynomial

/-!
# Finite register machines for classical address generation
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Machine

open Execution

/-- Synchronous register updates use unsigned arithmetic. Both division
and remainder are total under the usual conventions of natural numbers. -/
inductive Op where
  | add | sub | mul | div | mod | eq | lt | xor | land | lor
  deriving DecidableEq

def Op.eval (x y : ℕ) : Op → ℕ
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .div => x/y
  | .mod => x%y
  | .eq => if x = y then 1 else 0
  | .lt => if x < y then 1 else 0
  | .xor => x ^^^ y
  | .land => x &&& y
  | .lor => x ||| y

/-- A program has a fixed number of registers. Expressions can read the
old register bank, never an arbitrary function of the input. -/
inductive Expr (R : Type) where
  | get (i : R)
  | lit (n : ℕ)
  | binary (op : Op) (x y : Expr R)
  | select (t yes no : Expr R)

variable {R : Type}

def Expr.eval (x : R → ℕ) : Expr R → ℕ
  | .get i => x i
  | .lit n => n
  | .binary op u v => op.eval (u.eval x) (v.eval x)
  | .select t yes no => if t.eval x = 0 then no.eval x else yes.eval x

def step (F : R → Expr R) (x : R → ℕ) : R → ℕ := fun i => (F i).eval x

def Bounded (F : R → Expr R) (x : R → ℕ) (fuel w : ℕ) : Prop :=
  ∀ k ≤ fuel, ∀ i, ((step F)^[k] x) i ≤ 2^w

def Expr.size : Expr R → ℕ
  | .get _ => 1
  | .lit n => Nat.clog 2 (n+1) + 1
  | .binary _ u v => u.size + v.size + 1
  | .select t yes no => t.size + yes.size + no.size + 1

theorem Expr.size_pos (e : Expr R) : 0 < e.size := by
  cases e <;> simp [Expr.size]

end CoulombDynamics.Uniform.Machine
