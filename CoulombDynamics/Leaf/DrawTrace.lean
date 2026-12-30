module

public import CoulombDynamics.Leaf.Request

/-!
# Trace of a complete support request

The inherited multiplier is raised to one less than the number of
records. The gains of the two selectors depend only on the draw.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open Slots
namespace Request

variable {ι α V : Type*} {W w q N f s k : ℕ} {A : ℝ}
  [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  {B : Finset V → Matrix ι ι ℂ}
  (e : Fin W ↪ V) (P : ∀ t : Finset (Fin W), t.card ≤ q+1 →
    Scaled ι α (A * supportCost N t.card) (B (t.map e)))
  (hN : 1 ≤ N) (hA : 0 < A) (hW : f * W ≤ 8*N) (hw : W ≤ w)
  (hh : ∀ t, B t ≠ 0 → 1 ≤ t.card ∧ t.card ≤ q+1)
  {r : Request w q} {x y : ι} {u v : α} {p : Polar}

def weight (r : Request w q) (W f : ℕ) (p : Polar) :=
  ((p.times ((f:ℝ)^r.degree)).times (gain (drawSize w q) (r.bound W))).times
    (gain (binarySize (q+1)) (q+1))

theorem level_trace (hr : r.Valid W)
    (h : (P hr.picked hr.small).Trace s k (x,u) (y,v) p) :
    (drawLevel e P hN hA hW hw r.degree r.degree_lt).Trace s k
      (x,r.draw,u) (y,r.draw,v)
      ((p.times ((f:ℝ)^r.degree)).times (gain (drawSize w q) (r.bound W))) := by
  simp only [drawLevel]
  split
  next hz => exact False.elim (hr.pos.ne' hz)
  next hz =>
    let : NeZero W := ⟨hz⟩
    apply Scaled.Trace.cast
    apply Scaled.Trace.relax
    apply Scaled.Trace.binary _ _ _ hr.draw
    split
    next hu =>
      simp only [id]
      apply Scaled.Trace.mpr
      · apply Scaled.Trace.cast
        exact h.factor _
      · rw [ite_eq_left hu]
    next hu => exact False.elim (hu hr.strict)

theorem group_trace (hr : r.Valid W)
    (h : (P hr.picked hr.small).Trace s k (x,u) (y,v) p) :
    (groupBlock e P hN hA hW hw hh).Trace s k
      (x,r.count,r.draw,u) (y,r.count,r.draw,v) (r.weight W f p) := by
  unfold groupBlock weight
  apply Scaled.Trace.cast
  unfold Scaled.degree
  apply Scaled.Trace.cast
  apply Scaled.Trace.binary _ _ _ hr.count
  exact level_trace e P hN hA hW hw hr h

end Request
end CoulombDynamics.Leaf
