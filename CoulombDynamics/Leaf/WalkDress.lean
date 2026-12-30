module

public import CoulombDynamics.Leaf.WalkCombine
public import CoulombDynamics.Leaf.Dress

/-!
# Correctness of the linear insertion scan

The induction follows the remaining order, matching the strong
recursion defining the iterated adjoint. The pending block is an
arbitrary cache walk satisfying the table observation.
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

theorem dress_realizes (a i d : ℕ) (hd : d ≤ q)
    {F : Table (Label n σ) (Config n m g) k}
    {B : TablePath m J D (rate m J D) F} {W : Walk m α}
    (h : P.TableRun L W B (a+d) s)
    (he : P.Ready L a d) :
    P.Run L (P.dress s p (L.marker S) κ D a d i 0 W)
      (adInsertions (inversePath p S hm hκ hD hJ hc) (rate_pos hJ hD m)
        (zero_lt_one.trans_le hD) d hd B) a i s := by
  induction d using Nat.strongRecOn generalizing k i W with
  | ind d ih =>
    cases d with
    | zero =>
      unfold adInsertions
      rw [Nat.strongRecOn_eq,dress]
      apply Run.mpr
      · rw [adTable]
      · exact (h.begin i).cast _
    | succ d =>
      let j := P.choice d i
      have hj : j ≤ d := P.choice_le d i
      unfold adInsertions
      rw [Nat.strongRecOn_eq,dress]
      simp only [ite_true]
      apply Run.mpr
      · rw [adTable]
      · apply Run.average
        apply Run.mpr
        · rw [dite_eq_left (Nat.le_of_lt_succ (Nat.mod_lt (P.ctrl i).val (Nat.succ_pos d)))]
        · apply Run.extend
          apply Run.cast
          rw [P.dress_skip _ _ _ _ _ _ _ _ _ hj,Nat.sub_sub_self (Nat.le_of_lt_succ (Nat.mod_lt (P.ctrl i).val (Nat.succ_pos d)))]
          have hpos : a+(d-j)+(j+1) = a+(d+1) := by omega
          rw [← hpos] at h
          have hleft := P.inverse_realizes L p S hm hκ hD hJ hc hs (a+(d-j)) j
            (fun l hl hu => he l (by omega) (by omega))
          have hnext := h.combine hleft (rate_pos hJ hD m) (zero_lt_one.trans_le hD)
          have hi := ih (d-j) (by omega) (i+1+j) (by omega) hnext
            (fun l hl hu => he l hl (by omega))
          exact hi

end Pattern
end CoulombDynamics.Leaf
