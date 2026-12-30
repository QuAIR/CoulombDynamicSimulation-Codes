module

public import CoulombDynamics.Leaf.Trace

/-!
# Tracing signed energy filters and free phases

A failed parent may leave any candidate state. Its zero score still
forces both the filtered and phase-adjusted results to be zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Workspace

namespace Polar

def passing (p : Polar) (d r : ℝ) := if |d| ≤ r then p else scalar 0

def divideBand (p : Polar) (d r : ℝ) :=
  if r < |d| ∧ |d| ≤ 2*r then p.times d⁻¹ else scalar 0

def picture (p : Polar) (z d t : ℝ) :=
  ((phase 0 (-1/2)).combine ((phase (d⁻¹*t*z) 0).combine p)).times d⁻¹

theorem phase_gap (d t z : ℝ) : (phase (d⁻¹*t*z) 0).value = gapPhase d t z := by
  rw [value_phase,zero_mul,add_zero,cis,gapPhase,Complex.ofReal_mul]
  congr 1
  ring

theorem phase_negI : (phase 0 (-1/2)).value = -Complex.I := by
  rw [value_phase,zero_add,cis,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat,
    show -1 / 2 * (Real.pi : ℂ) * Complex.I = -(Real.pi / 2 * Complex.I) by ring,
    Complex.exp_neg,Complex.exp_pi_div_two_mul_I]
  simp

end Polar

namespace Scaled.Trace

variable {ι α : Type*} [DecidableEq ι] [Fintype α] {E : ι → ℝ}
  {X : Matrix ι ι ℂ} {a b r : ℝ} {s k : ℕ} {x y : ι × α} {p : Polar}

theorem pass {B : Scaled ι α a X} (h : B.Trace s k x y p) (E : ι → ℝ) (r : ℝ) :
    (B.pass E r).Trace s k x y (p.passing (E y.1-E x.1) r) := by
  constructor
  · rw [score_pass,Polar.passing]
    by_cases hz : B.score x = 0
    · rw [hz,ite_self]
      have hm := h.models
      rw [hz] at hm
      split
      · exact hm
      · exact Polar.Models.of_eq (by simp)
    · rw [h.forward hz]
      split
      · exact h.models
      · exact Polar.Models.of_eq (by simp)
  · rw [score_pass]
    exact fun hh => h.forward (fun hz => hh (by rw [hz,ite_self]))

theorem shrink {B : Scaled ι α a (Frame.pass E b X)} (h : B.Trace s k x y p) (hr : r ≤ b) :
    (B.shrink hr).Trace s k x y (p.passing (E y.1-E x.1) r) := by
  unfold Scaled.shrink
  apply cast
  exact h.pass E r

theorem band {B : Scaled ι α a (Frame.pass E (2*r) X)} (h : B.Trace s k x y p) (hr : 0 < r) :
    (B.band hr).Trace s k x y (p.divideBand (E y.1-E x.1) r) := by
  constructor
  · rw [score_band,Polar.divideBand]
    dsimp only
    by_cases hz : B.score x = 0
    · rw [hz,zero_div,ite_self]
      have hm := h.models
      rw [hz] at hm
      split
      · simpa only [mul_zero] using hm.times (E y.1-E x.1)⁻¹
      · exact Polar.Models.of_eq (by simp)
    · rw [h.forward hz]
      split
      · rw [div_eq_mul_inv,mul_comm,← Complex.ofReal_inv]
        exact h.models.times _
      · exact Polar.Models.of_eq (by simp)
  · rw [score_band]
    dsimp only
    exact fun hh => h.forward (fun hz => hh (by rw [hz,zero_div,ite_self]))

theorem inPicture [Fintype ι] {B : Scaled ι α a X} (h : B.Trace s k x y p)
    (E : ι → ℝ) (d t : ℝ) :
    (B.inPicture E d t).Trace s k x y (p.picture (E y.1-E x.1) d t) := by
  unfold Scaled.inPicture
  apply cast
  apply factor
  apply attenuate _ _ _ _ Polar.phase_negI
  apply h.filter
  exact Polar.phase_gap _ _ _

end Scaled.Trace
end CoulombDynamics.Leaf
