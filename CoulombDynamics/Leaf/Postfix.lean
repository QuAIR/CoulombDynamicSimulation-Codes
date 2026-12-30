module

public import CoulombDynamics.Leaf.Expression
public import CoulombDynamics.Execution.Address

/-!
# A numerical tape for the signed arithmetic expressions

The encoder pushes children in postfix order. One instruction suffices
for every operation, with a separate charge for literal digits. A data
reference is a numerical wire address and carries no evaluator.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Expr

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution

inductive Token (I : Type) where
  | input (j : I)
  | literal (z : ℤ)
  | negative
  | root
  | plus
  | times
  | quotient
  | select

namespace Token
variable {I J K : Type}

def map (f : I → J) : Token I → Token J
  | .input i => .input (f i)
  | .literal z => .literal z
  | .negative => .negative
  | .root => .root
  | .plus => .plus
  | .times => .times
  | .quotient => .quotient
  | .select => .select

def price : Token I → ℕ
  | .literal z => Nat.log 2 z.natAbs + 1
  | _ => 1

theorem positive (a : Token I) : 1 ≤ a.price := by cases a <;> simp [price]

@[simp] theorem price_map (f : I → J) (a : Token I) : (a.map f).price = a.price := by
  cases a <;> rfl

@[simp] theorem roundtrip (e : I ≃ J) (a : Token I) :
    (a.map e).map e.symm = a := by
  cases a <;> simp [map]

end Token

variable {I J : Type}

def put : Expr I → List (Token I) → List (Token I)
  | .var i, t => .input i :: t
  | .lit z, t => .literal z :: t
  | .neg x, t => put x (.negative :: t)
  | .root x, t => put x (.root :: t)
  | .add x y, t => put x (put y (.plus :: t))
  | .mul x y, t => put x (put y (.times :: t))
  | .quot x y, t => put x (put y (.quotient :: t))
  | .branch x y u v, t => put x (put y (put u (put v (.select :: t))))

def tape (e : Expr I) := e.put []

def price (t : List (Token I)) : ℕ := (t.map Token.price).sum

@[simp] theorem price_nil : price ([] : List (Token I)) = 0 := rfl

@[simp] theorem price_cons (x : Token I) (t : List (Token I)) :
    price (x::t) = x.price + price t := by simp [price]

theorem price_map (t : List (Token I)) (f : I → J) :
    price (t.map (Token.map f)) = price t := by
  induction t <;> simp_all

theorem length_le_price (t : List (Token I)) : t.length ≤ price t := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih =>
    rw [List.length_cons,price_cons]
    have := a.positive
    omega

theorem price_member {x : Token I} {t : List (Token I)} (h : x ∈ t) :
    x.price ≤ price t := by
  induction t with
  | nil => simp at h
  | cons a t ih =>
    rw [price_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem literal_bits {z : ℤ} {t : List (Token I)} (h : Token.literal z ∈ t) :
    z.natAbs < 2^price t := by
  have hp := price_member h
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) z.natAbs).trans_le
    (Nat.pow_le_pow_right (by decide) hp)

theorem price_put (e : Expr I) (t : List (Token I)) :
    price (e.put t) = e.weight + price t := by
  induction e generalizing t <;> simp_all [put,weight,Token.price,add_assoc]

@[simp] theorem price_tape (e : Expr I) : price e.tape = e.weight := by
  rw [tape,price_put,price_nil,add_zero]

theorem tape_size (e : Expr I) : e.tape.length ≤ e.weight :=
  (length_le_price _).trans_eq e.price_tape

end CoulombDynamics.Leaf.Expr
