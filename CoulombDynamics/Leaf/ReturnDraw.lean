module

public import CoulombDynamics.Leaf.ReturnTape
public import CoulombDynamics.Leaf.Draw

/-!
# The ordered support draw is left in place on return

The empty group and non-increasing lists have zero score. Every used
draw retains its length, list of slots and copy number.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

variable {ι α V : Type*} {W w q N f : ℕ} {A : ℝ}

def toggleGroup (r : α → α) : GroupPaths w q α → GroupPaths w q α :=
  Prod.map id (Prod.map id r)

variable [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  {B : Finset V → Matrix ι ι ℂ}
  (e : Fin W ↪ V) (P : ∀ s : Finset (Fin W), s.card ≤ q+1 →
    Scaled ι α (A * supportCost N s.card) (B (s.map e)))
  (hN : 1 ≤ N) (hA : 0 < A) (hW : f * W ≤ 8*N) (hw : W ≤ w)

theorem returns_drawLevel (j : ℕ) (hj : j < q+1)
    {r : α → α} (h : ∀ s hs, (P s hs).Returns r) :
    (drawLevel e P hN hA hW hw j hj).Returns (Prod.map id r) := by
  classical
  simp only [drawLevel]
  split
  next hz =>
    subst W
    apply Scaled.Returns.cast
    apply Scaled.Returns.zero
  next hz =>
    let : NeZero W := ⟨hz⟩
    apply Scaled.Returns.cast
    apply Scaled.Returns.relax
    apply Scaled.Returns.binarySelect
    intro u
    split
    next hu =>
      simp only [id,Scaled.Returns]
      erw [Scaled.path_mpr _ _ (ite_eq_left hu)]
      exact h _ _
    next hu =>
      simp only [id,Scaled.Returns]
      erw [Scaled.path_mpr _ _ (ite_eq_right hu)]
      exact Channel.Retraces.zero _ _ _

theorem returns_groupBlock (hh : ∀ s, B s ≠ 0 → 1 ≤ s.card ∧ s.card ≤ q+1)
    {r : α → α} (h : ∀ s hs, (P s hs).Returns r) :
    (groupBlock e P hN hA hW hw hh).Returns (toggleGroup r) := by
  unfold groupBlock
  apply Scaled.Returns.cast
  exact Scaled.Returns.degree _ (fun j hj => returns_drawLevel e P hN hA hW hw j hj h)

end CoulombDynamics.Leaf
