module

public import CoulombDynamics.Partition.Natural

/-!
# A common cubic allowance per elementary word operation
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Natural

open Workspace Workspace.Network Execution

variable {I : Type} [Fintype I] [DecidableEq I] {w : ℕ}

def fee (w : ℕ) := 32*w^3 + 256*w^2 + 256*w + 64

theorem fee_mono : Monotone fee := by
  intro a b h
  unfold fee
  gcongr

@[simp] theorem size_literal (w a : ℕ) : (literal I w a).size = w := by simp [literal]

@[simp] theorem size_resizeTo (u : ℕ) (p : WordNet I w) :
    (resizeTo u p).size = p.size + u + w := by simp [resizeTo]

theorem size_sum (p q : WordNet I w) :
    (sum p q).size ≤ p.size + q.size + fee w := by
  simp only [sum, size_thenNet, size_fork, Fintype.card_sum, Fintype.card_fin, fee]
  nlinarith [Network.size_add w]

theorem size_product (p q : WordNet I w) :
    (product p q).size ≤ p.size + q.size + fee w := by
  simp only [product, size_thenNet, size_fork, Fintype.card_sum, Fintype.card_fin, fee]
  nlinarith [Network.size_mul w]

theorem size_minus (p q : WordNet I w) :
    (minus p q).size ≤ p.size + q.size + fee w := by
  simp only [minus, size_thenNet, size_fork, Fintype.card_sum, Fintype.card_fin, fee]
  nlinarith [Network.size_sub w]

theorem size_quotient (p q : WordNet I w) :
    (quotient p q).size ≤ p.size + q.size + fee w := by
  simp only [quotient, size_thenNet, size_fork, Fintype.card_sum, Fintype.card_fin, fee]
  nlinarith [Network.size_div w]

theorem size_remainder (p q : WordNet I w) :
    (remainder p q).size ≤ p.size + q.size + fee w := by
  simp only [remainder, size_thenNet, size_fork, Fintype.card_sum, Fintype.card_fin, fee]
  nlinarith [Network.size_rem w]

theorem size_leq (p q : WordNet I w) :
    (leq p q).size ≤ p.size + q.size + fee w := by
  simp only [leq, size_thenNet, size_fork, Fintype.card_sum, Fintype.card_fin, fee]
  nlinarith [Network.size_ge w]

theorem size_less (p q : WordNet I w) :
    (less p q).size ≤ p.size + q.size + fee w := by
  simp only [less, leq, size_negate, size_thenNet, size_fork, Fintype.card_sum, Fintype.card_fin, fee]
  nlinarith [Network.size_ge w]

theorem size_eqv (p q : WordNet I w) :
    (eqv p q).size ≤ p.size + q.size + fee w := by
  simp only [eqv, size_thenNet, size_fork, Fintype.card_sum, Fintype.card_fin, fee]
  nlinarith [Network.size_equal w]

end CoulombDynamics.Partition.Natural
