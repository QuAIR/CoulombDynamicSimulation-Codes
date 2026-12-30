module

public import CoulombDynamics.Leaf.WalkDress

/-!
# Cache semantics of both homogeneous numerators

An inverse chain represents a generator coefficient. A selected
retained chain with the insertion scan represents the conjugated
coefficient. Both occupy exactly the same number of address slots.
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

variable [Fintype α] (p : Parameters) (S : Charges σ) {κ D : ℝ}
  (hm : 1 ≤ m) (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D) (hJ : 1 ≤ J)
  (hc : Covers (energy κ : Config n m g → ℝ) D J) (hs : 8 ≤ s)

include hs

theorem rotation_realizes (a d : ℕ) (he : P.Ready L a (d+1)) :
    Realizes L (P.inverse s p (L.marker S) κ D a d)
      (rotationPath p S hm hκ hD hJ hc q d (P.edges L a (d+1)))
      (P.coins a (d+1) a (d+1)) (Set.Ico a (a+(d+1))) s (d+1) := by
  unfold rotationPath
  apply Realizes.relax
  exact (P.tag_realizes L a (P.inverse_realizes L p S hm hκ hD hJ hc hs a d he)).unused
    (fetch P.ctrl a (d+1))

theorem center_realizes (a d : ℕ) (hd : d ≤ q) (he : P.Ready L a (d+1)) :
    Realizes L (P.core s p (L.marker S) κ D a a d)
      (centerPath p S hm hκ hD hJ hc d hd (P.edges L a (d+1)))
      (P.coins a (d+1) a (d+1)) (Set.Ico a (a+(d+1))) s (d+1) := by
  let j := P.choice d a
  have hj : j ≤ d := P.choice_le d a
  unfold centerPath core
  apply Realizes.cast
  unfold centerInsertions
  apply Run.average
  apply Run.mpr
  · rw [dite_eq_left (Nat.le_of_lt_succ (Nat.mod_lt (P.ctrl a).val (Nat.succ_pos d)))]
  · apply Run.extend
    apply Run.cast
    rw [P.dress_skip _ _ _ _ _ _ _ _ _ hj,Nat.sub_sub_self (Nat.le_of_lt_succ (Nat.mod_lt (P.ctrl a).val (Nat.succ_pos d)))]
    apply P.dress_realizes L p S hm hκ hD hJ hc hs
    · unfold TableRun
      apply Realizes.relax
      exact P.tag_realizes L _ (P.retained_realizes L p S hm hκ hD hJ hc hs (a+(d-j)) j
        (fun l hl hu => he l (by omega) (by omega)))
    · exact fun l hl hu => he l hl (by omega)

end Pattern
end CoulombDynamics.Leaf
