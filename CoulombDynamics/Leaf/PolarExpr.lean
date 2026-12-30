module

public import CoulombDynamics.Leaf.FractionSize
public import CoulombDynamics.Leaf.Prediction
public import CoulombDynamics.Uniform.Words

/-!
# Integer formulas for polar thresholding

The ticket count and phase word are evaluated by the same integer
expression compiler as the reversible transfer. Each sampled constant
enters the construction through its explicit signed code.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model CoulombDynamics.Uniform
open CoulombDynamics.Leaf.Expr

namespace Fraction

variable {I : Type} (r : I → ℤ)

def dyadic (s : ℕ) (x : Expr I) : Fraction I :=
  ⟨x,lit ((2:ℤ)^s),by intro v; rw [eval_lit]; positivity⟩

def radix (s : ℕ) : Fraction I := integer (lit ((2:ℤ)^s))
def piWord (s : ℕ) : Fraction I := dyadic s (lit (piSample s).code)
def inversePi (s : ℕ) : Fraction I := dyadic s (lit (max 0 ((invPiSample s).code-1)))

@[simp] theorem value_dyadic (s : ℕ) (x : Expr I) :
    value r (dyadic s x) = gridValue s (eval r x) := by simp [value,dyadic,gridValue]

@[simp] theorem value_radix (s : ℕ) : value r (radix s) = (2:ℝ)^s := by simp [radix]
@[simp] theorem value_piWord (s : ℕ) : value r (piWord s) = gridValue s (piSample s).code := by
  simp [piWord]

@[simp] theorem value_inversePi (s : ℕ) : value r (inversePi s) = (invPiSample s).down := by
  rw [inversePi,value_dyadic,eval_lit,DyadicSample.down_code]

theorem weight_radix_lit (s : ℕ) : (lit (I:=I) ((2:ℤ)^s)).weight = s+1 := by
  rw [weight_lit,Int.natAbs_pow,show (2:ℤ).natAbs = 2 from rfl,Nat.log_pow (by decide)]

@[simp] theorem width_dyadic (s : ℕ) (x : Expr I) :
    (dyadic s x).width = x.weight+(s+1) := by rw [width,dyadic]; exact congrArg _ (weight_radix_lit _)

@[simp] theorem width_radix (s : ℕ) : (radix (I:=I) s).width = s+2 := by
  rw [radix,width_integer,weight_radix_lit]

theorem width_piWord (s : ℕ) : (piWord (I:=I) s).width ≤ 2*s+5 := by
  rw [piWord,width_dyadic]
  have h := lit_bound (I:=I) (pi_code_bound s)
  omega

theorem width_inversePi (s : ℕ) : (inversePi (I:=I) s).width ≤ 2*s+3 := by
  have he : (max 0 ((invPiSample s).code-1)).natAbs ≤ 2^(0+1+s) := by
    have h := reciprocal_code_bound s
    omega
  rw [inversePi,width_dyadic]
  have h := lit_bound (I:=I) he
  omega

end Fraction

structure PolarExpr (I : Type) where
  scale : Fraction I
  radians : Fraction I
  turns : Fraction I

namespace PolarExpr

open Fraction

variable {I : Type} (r : I → ℤ) (p : PolarExpr I)

def read : Polar := ⟨value r p.scale,value r p.radians,value r p.turns⟩

def positiveTurns := p.turns + integer p.scale.sign

def reduced :=
  let two := integer (lit (I:=I) 2)
  let t := p.positiveTurns / two
  two * (t - integer t.floor)

def angle (s : ℕ) := p.radians + p.reduced * piWord s

def code (s : ℕ) := (p.angle s * radix s).floor

def count (s : ℕ) := (p.scale.magnitude * radix s).floor

theorem positive_eval :
    value r p.positiveTurns = (p.read r).positiveTurns := by
  rw [positiveTurns,value_add,value_integer,Fraction.eval_sign]
  change _ = value r p.turns + if value r p.scale < 0 then 1 else 0
  split <;> simp

theorem reduced_eval : value r p.reduced = (p.read r).reduced := by
  simp only [reduced,value_mul,value_integer,eval_lit,Int.cast_ofNat,value_sub,
    value_div,positive_eval,eval_floor,Polar.reduced,Int.fract]

theorem angle_eval (s : ℕ) : value r (p.angle s) = (p.read r).approximation s := by
  rw [angle,value_add,value_mul,reduced_eval,value_piWord]
  rfl

theorem code_eval (s : ℕ) : eval r (p.code s) = (p.read r).phaseCode s := by
  rw [code,eval_floor,value_mul,angle_eval,value_radix]
  rfl

theorem count_eval (s : ℕ) : eval r (p.count s) = ((p.read r).count s : ℤ) := by
  rw [count,eval_floor,value_mul,value_magnitude,value_radix,Polar.count,Grid.cut,
    Int.natCast_floor_eq_floor (by positivity),Nat.cast_pow,Nat.cast_ofNat]
  rfl

end PolarExpr
end CoulombDynamics.Leaf
