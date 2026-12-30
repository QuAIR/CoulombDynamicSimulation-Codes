module

public import CoulombDynamics.Leaf.ReturnTape
public import CoulombDynamics.Leaf.ReturnCenter
public import CoulombDynamics.Leaf.Low

/-!
# Reverse paths on a selected local support

All three physical stages preserve the selected support addresses. The
phase from the interaction picture never removes a nonzero branch.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

variable {V : Type*} {N q n m J g : ℕ} {κ t : ℝ}
  {σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq V]
  {pack : Label n σ → V} {s : Finset V}
  (p : Parameters) (S : Charges σ) (L : Lookup (Position q) pack s)
  (hm : 1 ≤ m) (hκ : 4 ≤ κ * p.side^2)
  (hN : 1 ≤ N) (hq : 32 ≤ q) (hJ : 1 ≤ J)
  (hc : Covers (energy κ : Config n m g → ℝ) (chosenScale N m J q) J)

theorem returns_rotationBlock (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (rotationBlock p S L hm hκ hN hq hJ hc ht).Returns togglePaths := by
  classical
  unfold rotationBlock
  apply Scaled.Returns.cast
  apply Scaled.Returns.degree
  intro j hj
  apply Scaled.Returns.cast
  apply Scaled.Returns.attenuate
  apply returns_degreeBlock
  intro u
  apply Scaled.Returns.cast
  apply returns_rotationPath

theorem returns_centralBlock (t : ℝ) :
    (centralBlock p S L hm hκ hN hq hJ hc t).Returns togglePaths := by
  classical
  unfold centralBlock
  apply Scaled.Returns.cast
  apply Scaled.Returns.inPicture
  apply Scaled.Returns.degree
  intro j hj
  apply returns_degreeBlock
  intro u
  apply returns_centerPath

theorem returns_bareBlock (hn : 1 ≤ recordCount n σ) (κ t : ℝ) :
    (bareBlock (g:=g) p S L hm hn κ t).Returns id := by
  classical
  simp only [bareBlock]
  split
  · apply Scaled.Returns.cast
    apply Scaled.Returns.relax
    apply Scaled.Returns.inPicture
    exact L.returns_path (f:=id) (fun w => returns_bareCollision p S hm (w 0))
  · apply Scaled.Returns.cast
    apply Scaled.Returns.zero

end CoulombDynamics.Leaf
