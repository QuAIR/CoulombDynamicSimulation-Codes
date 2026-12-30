module

public import CoulombDynamics.Leaf.Postfix

/-!
# Recovery and intermediate bounds for expression tapes

All data fields of a tape are integers. The proof of its budget can be
erased. Rebuilding an expression uses a left-to-right stack whose live
weight never exceeds the transmitted weight.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Expr

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution (Address)

variable {I : Type} {n k : ℕ}

def parseStep (s : List (Expr I)) (a : Token I) : List (Expr I) :=
  match a, s with
  | .input i, _ => .var i :: s
  | .literal z, _ => .lit z :: s
  | .negative, x::r => .neg x :: r
  | .root, x::r => .root x :: r
  | .plus, y::x::r => .add x y :: r
  | .times, y::x::r => .mul x y :: r
  | .quotient, y::x::r => .quot x y :: r
  | .select, v::u::y::x::r => .branch x y u v :: r
  | _, _ => s

theorem parse_put (e : Expr I) (t : List (Token I)) (s : List (Expr I)) :
    (e.put t).foldl parseStep s = t.foldl parseStep (e::s) := by
  induction e generalizing s t <;> simp_all only [put,List.foldl_cons,parseStep]

@[simp] theorem parse_tape (e : Expr I) : e.tape.foldl parseStep [] = [e] :=
  e.parse_put [] []

def stackWeight (s : List (Expr I)) := (s.map weight).sum

theorem stack_step (s : List (Expr I)) (a : Token I) :
    stackWeight (parseStep s a) ≤ stackWeight s + a.price := by
  unfold parseStep
  split <;> simp only [stackWeight,List.map_cons,List.sum_cons,weight,Token.price] <;> omega

theorem stack_fold (t : List (Token I)) (s : List (Expr I)) :
    stackWeight (t.foldl parseStep s) ≤ stackWeight s + price t := by
  induction t generalizing s with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons,price_cons]
    have := stack_step s a
    exact (ih _).trans (by omega)

theorem price_take (t : List (Token I)) (j : ℕ) : price (t.take j) ≤ price t := by
  have h : price (t.take j) + price (t.drop j) = price t := by
    unfold price
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  omega

theorem stack_peak (t : List (Token I)) (j : ℕ) :
    stackWeight ((t.take j).foldl parseStep []) ≤ price t := by
  refine (stack_fold _ _).trans ?_
  simpa only [stackWeight,List.map_nil,List.sum_nil,zero_add] using price_take t j

structure TapeCode (n k : ℕ) where
  code : List (Token (Fin n))
  budget : price code ≤ k

namespace TapeCode

theorem length (c : TapeCode n k) : c.code.length ≤ k :=
  (length_le_price c.code).trans c.budget

theorem literal (c : TapeCode n k) {z : ℤ} (hz : Token.literal z ∈ c.code) :
    z.natAbs < 2^k :=
  (literal_bits hz).trans_le (Nat.pow_le_pow_right (by decide) c.budget)

variable [Fintype I] [Address I]

def pack (e : Expr I) (h : e.weight ≤ k) : TapeCode (Fintype.card I) k :=
  ⟨e.tape.map (Token.map (Address.number I)),by rw [price_map,price_tape]; exact h⟩

def unpack (I : Type) [Fintype I] [Address I] (c : TapeCode (Fintype.card I) k) :=
  c.code.map (Token.map (Address.number I).symm)

def read (I : Type) [Fintype I] [Address I] (c : TapeCode (Fintype.card I) k) : Expr I :=
  ((unpack I c).foldl parseStep []).headD (.lit 0)

@[simp] theorem unpack_pack (e : Expr I) (h : e.weight ≤ k) :
    unpack I (pack e h) = e.tape := by
  simp [pack,unpack,List.map_map,Function.comp_def]

@[simp] theorem read_pack (e : Expr I) (h : e.weight ≤ k) :
    read I (pack e h) = e := by
  rw [read,unpack_pack,parse_tape]
  rfl

end TapeCode
end CoulombDynamics.Leaf.Expr
