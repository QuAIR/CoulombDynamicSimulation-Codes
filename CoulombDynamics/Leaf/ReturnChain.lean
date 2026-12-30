module

public import CoulombDynamics.Leaf.Toggle
public import CoulombDynamics.Leaf.ReturnCollision

/-!
# Open, inverse and low-pass chains share the same reverse wiring

A band is retained at every intermediate stage. The extra terminal
direction is unused in both kinds of closed path.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model CoulombDynamics.Execution

variable {n m g J k : ℕ} {σ : Type*} {D κ : ℝ}
  (p : Parameters) (S : Charges σ) (hm : 1 ≤ m) (hκ : 4 ≤ κ * p.side^2)
  (hD : 1 ≤ D) (hJ : 1 ≤ J) (hc : Covers (energy κ : Config n m g → ℝ) D J)

theorem returns_startPath (J : ℕ) (e : Edge n σ) (v : ℕ) :
    (startPath (g:=g) p S hm hκ hD J e v).Returns toggleOpen := by
  unfold startPath
  apply Scaled.Returns.cast
  apply Scaled.Returns.rename (f:=Prod.map toggleChain id)
  · apply Scaled.Returns.unused
    apply Scaled.Returns.lowShrink
    apply returns_windowCollision
  · intro u
    rfl

theorem returns_appendBand {X : Op n m g} {u : ℕ} (B : OpenPath m J k (energy κ) D X u)
    (h : B.Returns toggleOpen) (e : Edge n σ) (v : ℕ) :
    (appendBand p S hm hκ hD hJ B e v).Returns (Scaled.togglePair toggleOpen id) := by
  unfold appendBand
  apply Scaled.Returns.cast
  apply Scaled.Returns.relax
  apply Scaled.Returns.pass
  apply Scaled.Returns.bracket
  · apply h.band
  · apply Scaled.Returns.lowShrink
    apply returns_windowCollision

theorem returns_appendPath {X : Op n m g} (B : ∀ u, OpenPath m J k (energy κ) D X u)
    (h : ∀ u, (B u).Returns toggleOpen) (e : Edge n σ) (v : ℕ) :
    (appendPath p S hm hκ hD hJ hc B e v).Returns toggleOpen := by
  let : NeZero J := ⟨by omega⟩
  unfold appendPath
  apply Scaled.Returns.cast
  apply Scaled.Returns.rename (f:=Prod.map id (Scaled.togglePair toggleOpen id))
  · apply Scaled.Returns.binarySelect
    intro i
    exact returns_appendBand p S hm hκ hD hJ (B i.val) (h _) e v
  · exact push_toggle

theorem returns_rawPath (k : ℕ) (w : Assignment (Label n σ) (k+1)) (v : ℕ) :
    (rawPath p S hm hκ hD hJ hc k w v).Returns toggleOpen := by
  induction k generalizing v with
  | zero => exact returns_startPath p S hm hκ hD J (w 0) v
  | succ k ih =>
    rw [rawPath]
    apply returns_appendPath
    exact fun _ => ih _ _

theorem returns_closeInverse {X : Op n m g} (B : ∀ u, OpenPath m J k (energy κ) D X u)
    (h : ∀ u, (B u).Returns toggleOpen) :
    (closeInverse hD hJ hc B).Returns toggleChain := by
  let : NeZero J := ⟨by omega⟩
  unfold closeInverse
  apply Scaled.Returns.cast
  apply Scaled.Returns.relax
  apply Scaled.Returns.rename (f:=Prod.map flipBit (Prod.map id toggleOpen))
  · apply Scaled.Returns.unused
    apply Scaled.Returns.binarySelect
    intro i
    apply Scaled.Returns.relax
    apply (h i).band
  · exact close_toggle

theorem returns_closeLow {X : Op n m g} (B : OpenPath m J k (energy κ) D X 0)
    (h : B.Returns toggleOpen) : (closeLow hD hJ B).Returns toggleChain := by
  unfold closeLow
  apply Scaled.Returns.relax
  apply Scaled.Returns.rename (f:=Prod.map flipBit (Prod.map id toggleOpen))
  · apply Scaled.Returns.unused
    apply Scaled.Returns.unused
    apply h.shrink
  · exact close_toggle

theorem returns_inversePath (k : ℕ) (w : Assignment (Label n σ) (k+1)) :
    (inversePath p S hm hκ hD hJ hc k w).Returns toggleChain :=
  returns_closeInverse hD hJ hc _ (returns_rawPath p S hm hκ hD hJ hc k w)

theorem returns_lowPath (k : ℕ) (w : Assignment (Label n σ) (k+1)) :
    (lowPath p S hm hκ hD hJ hc k w).Returns toggleChain :=
  returns_closeLow hD hJ _ (returns_rawPath p S hm hκ hD hJ hc k w 0)

end CoulombDynamics.Leaf
