module

public import CoulombDynamics.Uniform.Stream.IntegerRender
public import CoulombDynamics.Uniform.MachineCost

/-!
# A fixed unsigned register bank for the rational stack

The numerator is unpacked as its positive and negative parts. At
most two cells of the rational stack are live in the arithmetic
unit. Every command uses a fixed expression bank independent of
the precision, the input and the length of the formula.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Rotation.Interpreter.Bank

open Machine

inductive Reg
  | pos | neg | den | auxPos | auxNeg | auxDen
  deriving Fintype, DecidableEq

inductive Kind
  | neg | abs | inv | add | mul
  deriving Fintype, DecidableEq

def input (x y : Fraction) : Reg → ℕ
  | .pos => x.num.toNat
  | .neg => (-x.num).toNat
  | .den => x.den
  | .auxPos => y.num.toNat
  | .auxNeg => (-y.num).toNat
  | .auxDen => y.den

def output (x : Reg → ℕ) : Fraction :=
  ⟨(x .pos:ℤ)-(x .neg:ℤ),x .den⟩

def plus (i j : Reg) : Expr Reg := .binary .add (.get i) (.get j)

def productSum (a b c d : Reg) : Expr Reg :=
  .binary .add (.binary .mul (.get a) (.get b)) (.binary .mul (.get c) (.get d))

def code : Kind → Reg → Expr Reg
  | .neg, .pos => .get .neg
  | .neg, .neg => .get .pos
  | .neg, .den => .get .den
  | .abs, .pos => plus .pos .neg
  | .abs, .den => .get .den
  | .inv, .pos => .select (.get .pos) (.get .den) (.lit 0)
  | .inv, .neg => .select (.get .neg) (.get .den) (.lit 0)
  | .inv, .den => .select (plus .pos .neg) (plus .pos .neg) (.lit 1)
  | .add, .pos => productSum .pos .auxDen .den .auxPos
  | .add, .neg => productSum .neg .auxDen .den .auxNeg
  | .add, .den => .binary .mul (.get .den) (.get .auxDen)
  | .mul, .pos => productSum .pos .auxPos .neg .auxNeg
  | .mul, .neg => productSum .neg .auxPos .pos .auxNeg
  | .mul, .den => .binary .mul (.get .den) (.get .auxDen)
  | _, _ => .lit 0

def result (a : Kind) (x y : Fraction) : Fraction :=
  match a with
  | .neg => x.negative
  | .abs => x.magnitude
  | .inv => x.reciprocal
  | .add => x.plus y
  | .mul => x.times y

theorem exact_step (a : Kind) (x y : Fraction) :
    output (step (code a) (input x y)) = result a x y := by
  have hx : (x.num.toNat:ℤ) - (-x.num).toNat = x.num := by omega
  have hy : (y.num.toNat:ℤ) - (-y.num).toNat = y.num := by omega
  cases a
  · simp only [output,step,code,Expr.eval,input,result,Fraction.negative]
    congr 1
    omega
  · simp only [output,step,code,Expr.eval,input,result,Fraction.magnitude,plus,Op.eval]
    congr 1
    omega
  · by_cases hz : x.num = 0
    · simp [output,step,code,Expr.eval,input,result,Fraction.reciprocal,
        Fraction.literal,plus,Op.eval,hz]
    by_cases hp : 0 < x.num
    · have ht : x.num.toNat ≠ 0 := by omega
      have hu : (-x.num).toNat = 0 := by omega
      simp [output,step,code,Expr.eval,input,result,Fraction.reciprocal,plus,Op.eval,hz,
        hp,ht,hu]
      omega
    have ht : x.num.toNat = 0 := by omega
    have hu : (-x.num).toNat ≠ 0 := by omega
    simp [output,step,code,Expr.eval,input,result,Fraction.reciprocal,plus,Op.eval,hz,
      hp,ht,hu]
    omega
  · simp only [output,step,code,Expr.eval,input,result,Fraction.plus,productSum,Op.eval]
    congr 1
    push_cast
    linear_combination y.den * hx + x.den * hy
  · simp only [output,step,code,Expr.eval,input,result,Fraction.times,productSum,Op.eval]
    congr 1
    push_cast
    linear_combination ((y.num.toNat:ℤ) - (-y.num).toNat) * hx + x.num * hy

def compute (w : ℕ) (a : Kind) (x y : Fraction) :=
  output (tick (code a) (Machine.width (code a) w) (input x y))

variable {w : ℕ} {x y : Fraction}

theorem bounded (hx : x.Fits w) (hy : y.Fits w) : ∀ i, input x y i ≤ 2^w := by
  obtain ⟨_,_,_⟩ := hx
  obtain ⟨_,_,_⟩ := hy
  intro i
  cases i <;> simp only [input] <;> omega

theorem compute_eq (a : Kind) (hx : x.Fits w) (hy : y.Fits w) :
    compute w a x y = result a x y := by
  rw [compute,tick_eq _ (bounded hx hy),exact_step]

def commands := ∑ a : Kind, factor (code a)

theorem fee (a : Kind) (w : ℕ) :
    instructions (code a) 1 ≤ commands ∧
      Machine.storage (code a) w ≤ commands * (w+1) := by
  have ha : factor (code a) ≤ commands :=
    Finset.single_le_sum (f:=fun i => factor (code i)) (by intros; omega) (Finset.mem_univ a)
  obtain ⟨ht,hs⟩ := costs (code a) 1 w
  rw [mul_one] at ht
  exact ⟨ht.trans ha,hs.trans (Nat.mul_le_mul_right _ ha)⟩

end CoulombDynamics.Uniform.Rotation.Interpreter.Bank
