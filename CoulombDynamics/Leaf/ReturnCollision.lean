module

public import CoulombDynamics.Leaf.ReturnKick

/-!
# Physical collision addresses retrace exactly

All four ordered endpoint types are accounted for, including the zero
blocks for duplicate or noncanonical choices.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

theorem Scaled.path_mpr {ι α : Type*} [DecidableEq ι] [Fintype α] {X Y : Matrix ι ι ℂ}
    {a : ℝ} (h : Scaled ι α a X = Scaled ι α a Y) (B : Scaled ι α a Y) (he : X = Y) :
    (Eq.mpr h B).path = B.path := by
  subst Y
  rfl

variable {n m g : ℕ} {σ : Type*} (p : Parameters) (S : Charges σ)
  {κ w : ℝ} (hκ : 4 ≤ κ * p.side^2) (hm : 1 ≤ m)

theorem returns_windowCollision (hw : 1 ≤ w) (e : Edge n σ) :
    (windowCollision (g:=g) p S hκ hm hw e).Returns id := by
  rcases e with ⟨i|a,j|b⟩
  · by_cases h : i < j <;> simp only [windowCollision,h,dite_true,dite_false]
    · simp only [Scaled.Returns,id]
      erw [Scaled.path_mpr,Scaled.path_mpr]
      · apply Kick.returns_filtered
        intro v hv
        rwa [weight_neg]
      all_goals simp [collision,h,pair_eq_edge]
    · simp only [Scaled.Returns,id]
      erw [Scaled.path_mpr]
      erw [Scaled.path_mpr]
      exact Channel.Retraces.zero _ _ _
      all_goals simp [collision,h,low_zero]
  · simp only [windowCollision]
    apply Kick.returns_filtered
    intro v hv
    rw [sourceAmp_neg]
    exact fun he => hv ((starRingEnd ℂ).injective (he.trans (map_zero _).symm))
  all_goals
    simp only [windowCollision,Scaled.Returns,id]
    erw [Scaled.path_mpr _ _ (low_zero _ _)]
    exact Channel.Retraces.zero _ _ _

theorem returns_bareCollision (e : Edge n σ) :
    (bareCollision (g:=g) p S hm e).Returns id := by
  rcases e with ⟨i|a,j|b⟩
  · by_cases h : i < j <;> simp only [bareCollision,h,dite_true,dite_false]
    · simp only [Scaled.Returns,id]
      erw [Scaled.path_mpr,Scaled.path_mpr]
      · apply Kick.returns_bare
        intro v hv
        rwa [weight_neg]
      all_goals simp [collision,h,pair_eq_edge]
    · simp only [Scaled.Returns,id]
      erw [Scaled.path_mpr]
      exact Channel.Retraces.zero _ _ _
      simp [collision,h]
  · simp only [bareCollision]
    apply Kick.returns_bare
    intro v hv
    rw [sourceAmp_neg]
    exact fun he => hv ((starRingEnd ℂ).injective (he.trans (map_zero _).symm))
  · apply Scaled.Returns.zero
  · apply Scaled.Returns.zero

end CoulombDynamics.Leaf
