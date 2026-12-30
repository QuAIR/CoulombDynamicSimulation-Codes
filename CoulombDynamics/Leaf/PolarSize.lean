module

public import CoulombDynamics.Leaf.PolarExpr

/-!
# Resources of the final ticket checks

The arithmetic scale and the angle share the same word-width estimate.
This cost is independent of the number of physical basis states.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Leaf.Expr

namespace PolarExpr

open Fraction

variable {I : Type} (p : PolarExpr I)

def width := p.scale.width + p.radians.width + p.turns.width

theorem positive_width : p.positiveTurns.width ≤ 2*p.width + 14 := by
  apply (width_add p.turns (integer p.scale.sign)).trans
  rw [width_integer,width]
  have h := p.scale.weight_sign
  omega

theorem reduced_width : p.reduced.width ≤ 16*p.width + 740 := by
  let two := integer (lit (I:=I) 2)
  let t := p.positiveTurns / two
  have h₂ : two.width = 3 := rfl
  have ht : t.width ≤ 2*p.width + 44 := by
    apply (width_div p.positiveTurns two).trans
    have h := p.positive_width
    omega
  change (two * (t - integer t.floor)).width ≤ _
  rw [width_mul]
  have hs := width_sub t (integer t.floor)
  rw [width_integer] at hs
  have hf := t.weight_floor
  omega

theorem angle_width (s : ℕ) : (p.angle s).width ≤ 34*p.width + 4*s + 1500 := by
  unfold angle
  apply (width_add _ _).trans
  rw [width_mul]
  have h := p.reduced_width
  have hπ := width_piWord (I:=I) s
  unfold width at *
  omega

theorem code_weight (s : ℕ) : (p.code s).weight ≤ 102*p.width + 15*s + 4524 := by
  apply (weight_floor _).trans
  rw [width_mul,width_radix]
  have h := p.angle_width s
  omega

theorem count_weight (s : ℕ) : (p.count s).weight ≤ 3*p.width + 3*s + 30 := by
  apply (weight_floor _).trans
  rw [width_mul,width_magnitude,width_radix,width]
  omega

end PolarExpr
end CoulombDynamics.Leaf
