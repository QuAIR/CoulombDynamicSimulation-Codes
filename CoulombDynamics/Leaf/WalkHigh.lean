module

public import CoulombDynamics.Leaf.WalkCenter
public import CoulombDynamics.Leaf.WalkDegree

/-!
# Reel semantics of the two high-cutoff selectors

Degree selection and the final kinetic phase act on the same
registers in every branch. The contraction count is bounded by
the order of the frame.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace Pattern
open Walk Slots

variable {σ V : Type*} {n m g s J q k N : ℕ} {pack : Label n σ → V} {t : Finset V}
  (P : Pattern (Position q) J q) (L : Lookup (Position q) pack t)

variable [Fintype σ] [DecidableEq σ] [DecidableEq V]

section
variable (s : ℕ) (p : Parameters) (S : Charges σ) (κ D u : ℝ) (i : Fin (binarySize q))

def rotation : Walk m (Position q) :=
  let d := i.val%q
  let a := q-(d+1)
  order i ((P.fixed L (d+1) (P.inverse s p (L.marker S) κ D a d)).times (-(u^d)))

def central : Walk m (Position q) :=
  let d := i.val%q
  let a := q-(d+1)
  (order i (P.fixed L (d+1) (P.core s p (L.marker S) κ D a a d))).picture κ (D^2) u

end

variable (p : Parameters) (S : Charges σ) {κ : ℝ}
  (hm : 1 ≤ m) (hκ : 4 ≤ κ * p.side^2) (hN : 1 ≤ N) (hq : 32 ≤ q) (hJ : 1 ≤ J)
  (hc : Covers (energy κ : Config n m g → ℝ) (chosenScale N m J q) J) (hs : 8 ≤ s)
include hs

theorem rotation_correct {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (i : Fin (binarySize q)) :
    Realizes L (P.rotation L s p S κ (chosenScale N m J q) u i)
      (rotationBlock p S L hm hκ hN hq hJ hc hu) (P.paths i) (Set.Ico 0 q) s q := by
  unfold rotation rotationBlock
  apply Realizes.cast
  apply P.order_realizes L
  apply Realizes.cast
  apply Realizes.attenuate
  · apply P.fixed_realizes L
    intro he
    apply Realizes.cast
    exact P.rotation_realizes L p S hm hκ (chosenScale_ge hN hJ m q) hJ hc hs _ _ he
  · simp

theorem central_correct (u : ℝ) (i : Fin (binarySize q)) :
    Realizes L (P.central L s p S κ (chosenScale N m J q) u i)
      (centralBlock p S L hm hκ hN hq hJ hc u) (P.paths i) (Set.Ico 0 q) s q := by
  unfold central centralBlock
  apply Realizes.cast
  apply Realizes.picture
  apply P.order_realizes L
  apply P.fixed_realizes L
  intro he
  exact P.center_realizes L p S hm hκ (chosenScale_ge hN hJ m q) hJ hc hs _ _ _ he

end Pattern
end CoulombDynamics.Leaf
