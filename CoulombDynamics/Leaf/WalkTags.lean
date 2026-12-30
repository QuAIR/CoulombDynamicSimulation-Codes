module

public import CoulombDynamics.Leaf.Pattern

/-!
# Reading branch controls on contiguous intervals

A homogeneous insertion reserves one control per degree.
Only the first flag of an added chain enters the outer commutator.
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

variable {α σ V : Type*} {n m g s J q k j : ℕ} {pack : Label n σ → V} {t : Finset V}
  (P : Pattern α J q) (L : Lookup α pack t)

theorem tag_join (a j k : ℕ) (r : Reel m) :
    tagJoin m J j k (fetch P.tag (a+1) j,P.tag a,P.chain a (j+1) r,P.labels (a+(j+1)) k r) =
      P.labels a (j+1+k) r := by
  change Fin.appendEquiv (j+1) k
    (decorate m J (j+1) (Fin.cons (P.tag a) (fetch P.tag (a+1) j),P.chain a (j+1) r),
      P.labels (a+(j+1)) k r) = _
  rw [fetch.cons]
  exact fetch.append (P.tagged r) a (j+1) k

theorem ctrl_cons (a i d k : ℕ) (r : Reel m) :
    prependChoice q d _ (P.ctrl i,P.coins (i+1) d a k r) = P.coins i (d+1) a k r :=
  Prod.ext (fetch.cons P.ctrl i d) rfl

theorem ctrl_extend (a i k : ℕ) {d e : ℕ} (h : d ≤ e) (r : Reel m) :
    extendControls q d e h _
      (fetch P.ctrl i (e-d),P.coins (i+(e-d)) d a k r) = P.coins i e a k r := by
  suffices aux : ∀ {u} (hu : u+d = e),
      Equiv.arrowCongr (finCongr hu) (Equiv.refl _) (Fin.appendEquiv u d
        (fetch P.ctrl i u,fetch P.ctrl (i+u) d)) = fetch P.ctrl i e by
    exact Prod.ext (aux (Nat.sub_add_cancel h)) rfl
  intro u hu
  subst e
  exact fetch.append P.ctrl i u d

theorem tag_realizes {X : Op n m g} {z : ℝ} {B : Scaled _ (ChainCoins m J k) z X}
    {W : Walk m α} (a : ℕ)
    (h : Realizes L W B (P.chain a k) (Set.Ico a (a+k)) s k) :
    Realizes L W B.tag (P.labels a k) (Set.Ico a (a+k)) s k :=
  (h.unused (fetch P.tag a k)).rename (decorate m J k)

end Pattern
end CoulombDynamics.Leaf
