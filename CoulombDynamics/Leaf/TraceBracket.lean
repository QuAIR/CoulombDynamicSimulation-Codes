module

public import CoulombDynamics.Leaf.Trace

/-!
# Tracing the two directions of a commutator

Zero intermediate scores short-circuit the product rule. A successful
trace fixes the intermediate data and both final child addresses.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


namespace Scaled.Trace

variable {ι α β : Type*} [DecidableEq ι] [Fintype ι] [Fintype α] [Fintype β]
  {X Y : Matrix ι ι ℂ} {a b : ℝ} {s k l : ℕ} {x y z : ι} {p q : Polar}
  {u u' : α} {v v' : β} {B : Scaled ι α a X} {C : Scaled ι β b Y}

theorem bracket_first (h : C.Trace s l (x,v) (y,v') q)
    (g : B.Trace s k (y,u) (z,u') p) :
    (B.bracket C).Trace s (k+l) (x,0,u,v) (z,0,u',v') ((p.combine q).times 2) := by
  have he : (B.bracket C).score (x,0,u,v) = 2 * (B.score (y,u) * C.score (x,v)) := by
    rw [score_bracket,ite_eq_left rfl]
    by_cases hz : C.score (x,v) = 0
    · simp [hz]
    · rw [h.forward hz]
  constructor
  · rw [he,← Complex.ofReal_ofNat]
    exact (g.models.combine h.models).times 2
  · rw [he,forward_bracket,ite_eq_left rfl]
    dsimp only
    intro hh
    have hy := right_ne_zero_of_mul hh
    rw [h.forward (right_ne_zero_of_mul hy),g.forward (left_ne_zero_of_mul hy)]

theorem bracket_second (h : B.Trace s k (x,u) (y,u') p)
    (g : C.Trace s l (y,v) (z,v') q) :
    (B.bracket C).Trace s (k+l) (x,1,u,v) (z,1,u',v') ((p.combine q).times (-2)) := by
  have he : (B.bracket C).score (x,1,u,v) = -2 * (B.score (x,u) * C.score (y,v)) := by
    rw [score_bracket,ite_eq_right one_ne_zero]
    by_cases hz : B.score (x,u) = 0
    · rw [hz,mul_zero,zero_mul]
    · rw [h.forward hz,mul_comm (B.score (x,u))]
  constructor
  · rw [he,← Complex.ofReal_ofNat,← Complex.ofReal_neg]
    exact (h.models.combine g.models).times (-2)
  · rw [he,forward_bracket,ite_eq_right one_ne_zero]
    dsimp only
    intro hh
    have hy := right_ne_zero_of_mul hh
    rw [h.forward (left_ne_zero_of_mul hy),g.forward (right_ne_zero_of_mul hy)]

end Scaled.Trace
end CoulombDynamics.Leaf
