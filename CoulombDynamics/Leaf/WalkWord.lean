module

public import CoulombDynamics.Leaf.WalkSelect

/-!
# Testing the support of a path

Assignments are sampled with replacement. Invalid endpoints or an
incorrect packed image lead to a zero walk. Unused prefix wires are
read without imposing an artificial constant value.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace Walk

variable {α σ V β γ : Type*} {n m g s k l : ℕ} {pack : Label n σ → V} {t : Finset V}
  [Fintype β] [Fintype γ] {L : Lookup α pack t} {U W : Walk m α} {a b : ℝ}
  {X Y : Op n m g} {B : Scaled (Config n m g) β a X} {R T : Set ℕ}
  {A : Reel m → β}

theorem Realizes.keep [Nonempty γ] (h : Realizes L W B A R s k)
    (D : Reel m → γ) (hd : ∀ {r u : Reel m}, (∀ i, i ∉ R → r i = u i) → D r = D u) :
    Realizes L W (B.unused γ) (fun r => (D r,A r)) R s k := by
  intro x r
  obtain ⟨y,hy,hz,ha,hb⟩ := h x r
  refine ⟨y,hy,hz,ha,?_⟩
  have he := hd ha
  dsimp only
  rw [he]
  exact hb.unused (D r)

theorem Realizes.attenuate (h : Realizes L W B A R s k)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (v : ℝ) (hv : (v:ℂ) = z) :
    Realizes L (W.times v) (B.attenuate z hz) A R s k :=
  h.adjust (fun _ _ p => p.times v) (fun _ g =>
    g.attenuate z hz (Polar.scalar v) ((Polar.value_scalar _).trans hv))

variable [Fintype α] [Nonempty α] [DecidableEq σ] [DecidableEq V] [Fintype σ]
    {j : ℕ} {F : Table (Label n σ) (Config n m g) j}
    {G : ∀ w, Scaled _ β a (F w)}

def word (L : Lookup α pack t) (v : Assignment α j) (W : Walk m α) :=
  if L.validWord v then W.times (((Fintype.card α:ℝ)^2)^j) else stop

theorem realizes_word (v : Assignment α j)
    (h : L.validWord v → Realizes L W (G (L.unfoldWord v)) A R s k) :
    Realizes L (word L v W) (L.path G) (fun r => (v,A r)) R s k := by
  unfold Lookup.path word
  apply Realizes.cast
  rw [show ((Fintype.card α:ℝ)^2)^j = (Fintype.card (Assignment α j):ℝ) by
    simp [Assignment,pow_two]]
  by_cases hv : L.validWord v
  · rw [ite_eq_left hv]
    apply Realizes.select
    simp only [id,dite_eq_left hv]
    apply Realizes.mpr
    · exact h hv
    · rw [ite_eq_left hv]
  · rw [ite_eq_right hv]
    apply Realizes.rejected
    intro x r
    rw [Scaled.score_select]
    simp only [id,dite_eq_right hv]
    apply mul_eq_zero_of_right
    have aux (Y : Op n m g) (hy : Y = 0)
        (hb : Scaled _ β a Y = Scaled _ β a (0 : Op n m g)) :
        (Eq.mpr hb (Scaled.zero _ _ a)).score (x,A r) = 0 := by
      subst Y
      exact Scaled.score_zero _ _
    apply aux
    rw [ite_eq_right hv]

end Walk
end CoulombDynamics.Leaf
