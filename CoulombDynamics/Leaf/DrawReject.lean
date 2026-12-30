module

public import CoulombDynamics.Leaf.DrawTrace

/-!
# Rejection of an invalid support request

Zero width, an incomplete last copy or a repeated or unsorted
index all give zero score before any physical transition is needed.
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

theorem Scaled.score_mpr {ι α : Type*} [DecidableEq ι] [Fintype α] {a : ℝ}
    {X Y : Matrix ι ι ℂ} (he : Scaled ι α a X = Scaled ι α a Y)
    (B : Scaled ι α a Y) (h : X = Y) (x : ι × α) :
    (Eq.mpr he B).score x = B.score x := by subst X; rfl

namespace Request

variable {ι α V : Type*} {W w q N f s k : ℕ} {A : ℝ}
  [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  {B : Finset V → Matrix ι ι ℂ}
  (e : Fin W ↪ V) (P : ∀ t : Finset (Fin W), t.card ≤ q+1 →
    Scaled ι α (A * supportCost N t.card) (B (t.map e)))
  (hN : 1 ≤ N) (hA : 0 < A) (hW : f * W ≤ 8*N) (hw : W ≤ w)
  (hh : ∀ t, B t ≠ 0 → 1 ≤ t.card ∧ t.card ≤ q+1)
  {r : Request w q} {x y : ι} {u v : α} {p : Polar}

theorem level_zero_score (hc : fresh (q+1) (binarySize (q+1)) r.count.val)
    (hr : ¬r.Valid W) (x : ι) (u : α) :
    (drawLevel e P hN hA hW hw r.degree r.degree_lt).score (x,r.draw,u) = 0 := by
  simp only [drawLevel]
  split
  next hz =>
    subst W
    simp only [Scaled.score_cast,Scaled.score_zero]
  next hz =>
    let : NeZero W := ⟨hz⟩
    erw [Scaled.score_cast,Scaled.score_relax,Scaled.score_binary]
    split
    next hd =>
      apply mul_eq_zero_of_right
      split
      next hu => exact False.elim (hr ⟨hc,hd,(r.sorted_iff (Nat.pos_of_ne_zero hz)).mpr hu⟩)
      next hu =>
        simp only [id]
        erw [Scaled.score_mpr _ _ (ite_eq_right hu),Scaled.score_zero]
    · rfl

theorem group_zero_score (hr : ¬r.Valid W) (x : ι) (u : α) :
    (groupBlock e P hN hA hW hw hh).score (x,r.count,r.draw,u) = 0 := by
  unfold groupBlock Scaled.degree
  rw [Scaled.score_cast,Scaled.score_cast,Scaled.score_binary]
  split
  next hc => exact mul_eq_zero_of_right _ (level_zero_score e P hN hA hW hw hc hr x u)
  · rfl

end Request
end CoulombDynamics.Leaf
