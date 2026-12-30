module

public import CoulombDynamics.Leaf.FactorLog

/-!
# Quadratic expression size for accumulated rational phases

A new rational addend uses the previous denominator twice and
the previous numerator once. Denominators grow linearly, giving
a quadratic size bound for the final expression tree.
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

namespace Fraction

variable {I : Type} {x y : Fraction I} {n : ℕ}

structure Growth (x : Fraction I) (n : ℕ) : Prop where
  denom : x.den.weight ≤ 20*(n+1)
  width : x.width ≤ 64*(n+1)^2

theorem Growth.add (h : x.Growth n) (hy : y.width ≤ 18) : (x+y).Growth (n+1) := by
  have hd := h.denom
  have hw := h.width
  have ht := y.den_le
  change (Fraction.add x y).Growth _
  constructor
  · simp only [Fraction.add,weight_mul]
    omega
  · simp only [Fraction.width,Fraction.add,weight_mul,weight_add] at hw hy ht ⊢
    nlinarith

theorem Growth.mul (h : x.Growth n) (hy : y.width ≤ 18) : (x*y).Growth (n+1) := by
  have hd := h.denom
  have hw := h.width
  have ht := y.den_le
  constructor
  · change (Fraction.mul x y).den.weight ≤ _
    simp only [Fraction.mul,weight_mul]
    omega
  · rw [width_mul]
    nlinarith

end Fraction

namespace PolarExpr

variable {I : Type} (f : ℕ → PolarExpr I) (h : ∀ i, (f i).width ≤ 18)
include h

theorem history_growth (n : ℕ) :
    (history f n).scale.Growth n ∧ (history f n).radians.Growth n ∧
      (history f n).turns.Growth n := by
  induction n with
  | zero =>
    simp only [history,scalar]
    constructor
    · exact ⟨by change 1 ≤ 20; decide,by change 2 ≤ 64; decide⟩
    · exact ⟨⟨by change 1 ≤ 20; decide,by change 2 ≤ 64; decide⟩,⟨by change 1 ≤ 20; decide,by change 2 ≤ 64; decide⟩⟩
  | succ n ih =>
    have hf := h n
    unfold width at hf
    rw [history,combine]
    exact ⟨ih.1.mul (by omega),ih.2.1.add (by omega),ih.2.2.add (by omega)⟩

theorem history_width (n : ℕ) : (history f n).width ≤ 192*(n+1)^2 := by
  obtain ⟨ha,hb,hc⟩ := history_growth f h n
  unfold width
  linarith [ha.width,hb.width,hc.width]

end PolarExpr
end CoulombDynamics.Leaf
