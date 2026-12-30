module

public import CoulombDynamics.Leaf.ReturnSyntax
public import CoulombDynamics.Leaf.ReturnChain

/-!
# Reverse paths of the two homogeneous generators

The recursion follows the selected order. The same reversal works for
every assignment and does not inspect any momentum data.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

variable {ι β : Type*} [DecidableEq ι] [Fintype ι] {m J q d k : ℕ} {a D : ℝ}

omit [Fintype ι] in
theorem Insertions.Returns.mpr {F G : Table β ι k} (h :
    Insertions m J q D a d F = Insertions m J q D a d G) {B : Insertions m J q D a d G}
    (he : F = G) (g : B.Returns) : (Eq.mpr h B).Returns := by
  subst G
  exact g

variable {K : (j : ℕ) → Table β ι (j+1)}
  (H : ∀ j w, Scaled ι (ChainCoins m J (j+1)) (a^(j+1)) (K j w))
  (ha : 0 < a) (hD : 0 < D) (hH : ∀ j w, (H j w).Returns toggleChain)

include hH in
theorem returns_adInsertions (d : ℕ) (hd : d ≤ q) {k : ℕ} {F : Table β ι k}
    (B : TablePath m J D a F) (h : B.Returns) :
    (adInsertions H ha hD d hd B).Returns := by
  induction d using Nat.strongRecOn generalizing k with
  | ind d ih =>
    cases d with
    | zero =>
      unfold adInsertions
      rw [Nat.strongRecOn_eq]
      apply Insertions.Returns.mpr
      · rw [adTable]
      · exact (h.begin q).cast _
    | succ d =>
      unfold adInsertions
      rw [Nat.strongRecOn_eq]
      apply Insertions.Returns.mpr
      · rw [adTable]
      · apply Insertions.Returns.average
        intro j hj
        apply Insertions.Returns.mpr
        · rw [dite_eq_left hj]
        · apply Insertions.Returns.extend
          apply Insertions.Returns.cast
          exact ih (d-j) (by omega) (by omega) (TablePath.combine (H j) B ha hD)
            (TablePath.Returns.combine (hH j) h ha hD)

include hH in
theorem returns_centerInsertions {Y : (j : ℕ) → Table β ι (j+1)}
    (L : ∀ j w, Scaled ι (ChainCoins m J (j+1)) (D^2 * a^(j+1)) (Y j w))
    (hL : ∀ j w, (L j w).Returns toggleChain) (d : ℕ) (hd : d ≤ q) :
    (centerInsertions H ha hD L d hd).Returns := by
  unfold centerInsertions
  apply Insertions.Returns.average
  intro j hj
  apply Insertions.Returns.mpr
  · rw [dite_eq_left hj]
  · apply Insertions.Returns.extend
    apply Insertions.Returns.cast
    apply returns_adInsertions H ha hD hH
    intro w
    apply Scaled.Returns.relax
    exact (hL j w).tag

open CoulombDynamics.Model

variable {n g : ℕ} {σ : Type*} {κ : ℝ}
  (p : Parameters) (S : Charges σ) (hm : 1 ≤ m) (hκ : 4 ≤ κ * p.side^2)
  (hD' : 1 ≤ D) (hJ : 1 ≤ J) (hc : Covers (energy κ : Config n m g → ℝ) D J)

theorem returns_centerPath (d : ℕ) (hd : d ≤ q) (w : Assignment (Label n σ) (d+1)) :
    (centerPath p S hm hκ hD' hJ hc d hd w).Returns toggleSyntax := by
  unfold centerPath
  apply Scaled.Returns.cast
  exact returns_centerInsertions _ _ _ (returns_inversePath p S hm hκ hD' hJ hc) _
    (returns_lowPath p S hm hκ hD' hJ hc) d hd w

theorem returns_rotationPath (q d : ℕ) (w : Assignment (Label n σ) (d+1)) :
    (rotationPath p S hm hκ hD' hJ hc q d w).Returns toggleSyntax := by
  unfold rotationPath
  apply Scaled.Returns.relax
  exact (returns_inversePath p S hm hκ hD' hJ hc d w).tag.unused id

end CoulombDynamics.Leaf
