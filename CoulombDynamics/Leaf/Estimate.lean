module

public import CoulombDynamics.Leaf.Trace
public import CoulombDynamics.Leaf.Sliced

/-!
# Lifting cached traces to normalized channels

After retiming, the scale is exactly one half. Multiplying the
score by two recovers the channel amplitude. For a restricted
subsystem, a spectator-preserving candidate survives the slice.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace Channel

variable {ι κ γ α : Type*} {s q : ℕ} {x y : ι × α} {p : Polar}

structure Estimate (K : Channel ι α) (s q : ℕ) (x y : ι × α) (p : Polar) : Prop where
  models : p.Models s q (K.amp x)
  forward : K.amp x ≠ 0 → K.forward x = y

theorem Estimate.slice {K : Channel ι α} [DecidableEq γ]
    (e : ι ≃ κ × γ) (z : γ) {u : κ × α} (h : K.Estimate s q (enter e z u) y p)
    (hy : (e y.1).2 = z) : (K.slice e z).Estimate s q u (leave e y) p := by
  have he : (K.slice e z).amp u = K.amp (enter e z u) := by
    by_cases hz : K.amp (enter e z u) = 0
    · simp [Channel.slice,hz]
    · simp [Channel.slice,h.forward hz,hy]
  constructor
  · rw [he]
    exact h.models
  · rw [he]
    intro hn
    exact congrArg (leave e) (h.forward hn)

end Channel

namespace Scaled.Trace

variable {ι α : Type*} [DecidableEq ι] [Fintype α]
  {s q : ℕ} {x y : ι × α} {p : Polar} {X : Matrix ι ι ℂ}

theorem normalized {B : Scaled ι α (1/2) X} (h : B.Trace s q x y p) :
    B.path.Estimate s q x y (p.times 2) := by
  constructor
  · have hm := h.models.times 2
    rw [score,← mul_assoc,← Complex.ofReal_mul,show (2:ℝ)*(1/2) = 1 by norm_num,
      Complex.ofReal_one,one_mul] at hm
    exact hm
  · intro hn
    apply h.forward
    unfold score
    exact mul_ne_zero (by norm_num) hn

end Scaled.Trace
end CoulombDynamics.Leaf
