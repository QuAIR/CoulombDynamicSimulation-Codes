module

public import CoulombDynamics.Leaf.BuildPair
public import CoulombDynamics.Leaf.TableExpr

/-!
# Rational formulas for the band parameters

All square roots disappear from the band and window tests.
The only dynamic powers of two have exponents bounded by the
number of bands, so a short table suffices.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr
namespace Formula
variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d J : ℕ} {u v : X → ℕ} {D : X → ℝ}

def NatField.pay {P n i : X → ℕ}
    (h : NatField E a P) (g : NatField E b n) (j : NatField E d i) :
    Scalar E (16*(a+b+d+4)) (fun x => Walk.pay (P x) (n x) (i x)) := by
  have hh := h.div g
  refine ((Scalar.choose (j.lt (hh.mul g)) (h.scalar.div hh.scalar) (Scalar.zero E)).mono (b:=16*(a+b+d+4))
    (by omega)).congr ?_
  intro x
  by_cases h : i x < P x / n x * n x <;> simp [Walk.pay,gain,Slots.fresh,h]

def twoCost (J b : ℕ) := 2*(1 + J*(2*b+2*J+J+12))+4

def NatField.two_pow (h : NatField E b u) (hu : ∀ x, u x < J) :
    Scalar E (twoCost J b) (fun x => 2^u x) := by
  obtain ⟨t,ht,h⟩ := h
  have hn : NatField E (2*(1 + J*(2*b+2*J+J+12))+3) (fun x => 2^u x) := by
    refine ⟨Natural.powerTwo J t,(Natural.powerTwo_weight _ _).trans ?_,?_⟩
    · gcongr
    · intro x
      rw [Natural.powerTwo_value _ _ _ (by rw [h]; exact hu x),h]
  exact hn.scalar.congr (by intro x; simp)

structure Dyad (E : X → I → ℤ) (J b : ℕ) (u : X → ℕ) where
  read : NatField E (2*b+2*J+6) u
  lt : ∀ x, u x < J

def riseCost (J b : ℕ) := twoCost J (2*b+2*J+13)

namespace Dyad

def zero (E : X → I → ℤ) (b : ℕ) (hJ : 1 ≤ J) : Dyad E J b (fun _ => 0) :=
  ⟨(NatField.small E 0 (Nat.zero_le 0)).mono (by omega),fun _ => hJ⟩

def mod (h : NatField E b u) (hJ : 1 ≤ J) : Dyad E J b (fun x => u x % J) :=
  ⟨(h.mod (NatField.small E J le_rfl)).mono (by omega),fun x => Nat.mod_lt _ hJ⟩

variable (h : Dyad E J b u) (g : Dyad E J b v)

def pow (h : Dyad E J b u) : Scalar E (riseCost J b) (fun x => 2^u x) :=
  (h.read.mono (show _ ≤ 2*b+2*J+13 by omega)).two_pow h.lt

def high (h : Dyad E J b u) : Scalar E (riseCost J b) (fun x => rise (u x)) := by
  have hu := (h.read.add (NatField.small E 1 le_rfl)).div (NatField.small E 2 le_rfl)
  apply hu.two_pow
  intro x
  have := h.lt x
  omega

end Dyad

def windowCost (J b : ℕ) := 3*b + 2*riseCost J b + 32

namespace Dyad

def first (h : Dyad E J b u) (hd : Scalar E b D) :
    Scalar E (windowCost J b) (fun x => 2*D x*rise (u x)) :=
  (((Scalar.two E).mul hd).mul h.high).mono (by unfold windowCost; omega)

def width (h : Dyad E J b u) (g : Dyad E J b v) (hd : Scalar E b D) :
    Scalar E (windowCost J b) (fun x => window (D x) (rise (u x)) (rise (v x))) :=
  ((((Scalar.two E).mul hd).mul h.high).mul g.high).mono (by unfold windowCost; omega)

def power (h : Dyad E J b u) (hd : Scalar E b D) :
    Scalar E (windowCost J b) (fun x => radius (D x) (bandScale (u x))) := by
  refine (((hd.pow 2).mul h.pow).mono ?_).congr (fun x => (dyadic_radius _ _).symm)
  unfold windowCost
  omega

def upper (h : Dyad E J b u) (hd : Scalar E b D) :
    Scalar E (windowCost J b) (fun x => 2*radius (D x) (bandScale (u x))) := by
  refine (((Scalar.two E).mul ((hd.pow 2).mul h.pow)).mono ?_).congr ?_
  · unfold windowCost; omega
  · intro x; rw [bandScale,dyadic_radius]

def square (h : Dyad E J b u) (g : Dyad E J b v) (hd : Scalar E b D) :
    Scalar E (windowCost J b)
      (fun x => window (D x) (bandScale (u x)) (bandScale (v x)) ^ 2) := by
  refine ((((((Scalar.two E).mul hd).pow 2).mul h.pow).mul g.pow).mono ?_).congr ?_
  · unfold windowCost; omega
  · intro x
    simp only [window,bandScale,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^u x),
      Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^v x)]

end Dyad
end Formula
end CoulombDynamics.Leaf
