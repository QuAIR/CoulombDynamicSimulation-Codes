module

public import CoulombDynamics.Partition.Ladder
public import CoulombDynamics.Partition.Selector
public import CoulombDynamics.Partition.Interpolation
public import CoulombDynamics.Workspace.Angles

/-!
# Unary interpolation labels

The padding codes are first, with opposite signs. The remaining codes are
the interpolation nodes in increasing order. Their signs alternate, so a
phase of pi on every unary wire gives the desired coherent signs exactly.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Wall

open Finset Matrix Execution Workspace
open scoped Classical

variable {B A K n : ℕ}

def order (K : ℕ) : Fin K ⊕ Bool ≃ Fin (K + 1 + 1) :=
  (Equiv.sumComm _ _).trans
    (((Equiv.boolNot.trans finTwoEquiv.symm).sumCongr (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr (by omega))))

theorem order_inl (i : Fin K) : (order K (.inl i)).val = 2 + i.val := rfl
theorem order_true (K : ℕ) : (order K (.inr true)).val = 0 := rfl
theorem order_false (K : ℕ) : (order K (.inr false)).val = 1 := rfl

def label (K : ℕ) : Fin K ⊕ Bool ↪ Bits (Fin (K+1)) :=
  (order K).toEmbedding.trans (encode _)

theorem label_word (j : Fin K ⊕ Bool) : label K j = word (K+1) (order K j).val := rfl

def distribution (p : Fin K ⊕ Bool → ℝ) (i : ℕ) :=
  if hi : i < K + 1 + 1 then p ((order K).symm ⟨i, hi⟩) else 0

theorem distribution_at (p : Fin K ⊕ Bool → ℝ) (j : Fin K ⊕ Bool) :
    distribution p (order K j).val = p j := by
  rw [distribution, dite_eq_left (order K j).isLt, Fin.eta, Equiv.symm_apply_apply]

theorem distribution_nonneg {p : Fin K ⊕ Bool → ℝ} (hp : ∀ j, 0 ≤ p j) (i : ℕ) :
    0 ≤ distribution p i := by
  rw [distribution]
  split
  · exact hp _
  · exact le_rfl

theorem distribution_mass {p : Fin K ⊕ Bool → ℝ} (hs : ∑ j, p j = 1) :
    ∑ i ∈ range (K + 1 + 1), distribution p i = 1 := by
  rw [← Fin.sum_univ_eq_sum_range, ← hs]
  exact (Fintype.sum_equiv (order K) _ _ (fun j => (distribution_at p j).symm)).symm

def prepare (p : Fin K ⊕ Bool → ℝ) (hp : ∀ j, 0 ≤ p j) :=
  ladder (distribution p) (distribution_nonneg hp) (K+1)

theorem prepare_length (p : Fin K ⊕ Bool → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (prepare p hp).length = K + 1 := ladder_length _ _ _

theorem prepare_ket (p : Fin K ⊕ Bool → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :
    Code.eval (prepare p hp) *ᵥ ket 0 =
      ∑ j, (Real.sqrt (p j) : ℂ) • ket (label K j) := by
  rw [prepare, ladder_ket _ _ _ (distribution_mass hs)]
  exact (Fintype.sum_equiv (order K) _ _ (fun j => by rw [distribution_at]; rfl)).symm

theorem weight_sign (hb : 2 ≤ B) (ha : 2 ≤ A) (j : Fin K) :
    0 < (-1 : ℝ) ^ j.val * weight B A K j.val := by
  have h : ((range K).filter fun i => i < j.val) = range j.val := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  have hp : (∏ i ∈ range K, if i < j.val then (-1 : ℝ) else 1) = (-1) ^ j.val := by
    rw [← prod_filter, h, prod_const, card_range]
  rw [← hp, weight, ← prod_mul_distrib]
  apply Finset.prod_pos
  intro i _
  have hs := node_strict hb ha
  have h1 : 1 < node B A i := by
    have hu := hs.monotone (Nat.zero_le i)
    rw [node_zero] at hu
    have hb' : (2 : ℝ) ≤ B := by exact_mod_cast hb
    linarith
  rcases lt_trichotomy i j.val with hi | hi | hi
  · rw [ite_eq_left hi, ite_eq_left hi.ne, neg_one_mul]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr h1) (sub_pos.mpr (hs hi)))
  · simp [hi]
  · rw [ite_eq_right hi.not_gt, ite_eq_left hi.ne', one_mul]
    exact div_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr (hs hi))

def phase (n : ℕ) : Code (Fin n) := sweep fun i => [.one i (phasePulse Real.pi)]

theorem phase_length (n : ℕ) : (phase n).length = n := by simp [phase, length_sweep]

theorem phase_word (k : Fin (n + 1)) :
    Code.eval (phase n) *ᵥ ket (word n k.val) = (-1 : ℂ) ^ k.val • ket (word n k.val) := by
  have h := Phases.sweep (fun i : Fin n => single_angle i Real.pi (word n k.val))
  have hc : (∑ i : Fin n, ((word n k.val i).val : ℝ)) = k.val := by
    have hf : ((range n).filter fun i => i < k.val) = range k.val := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    have hv (i : Fin n) : ((word n k.val i).val : ℝ) = if i.val < k.val then 1 else 0 := by
      unfold word
      split <;> simp
    simp only [hv]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < k.val then (1 : ℝ) else 0),
      ← sum_filter, hf, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [← mul_sum, hc] at h
  have he : cis (Real.pi * k.val) = (-1 : ℂ) ^ k.val := by
    rw [cis, Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm (_ : ℂ) (k.val : ℂ),
      mul_assoc, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  rw [← he]
  exact h.eval

theorem phase_label (j : Fin K ⊕ Bool) :
    Code.eval (phase (K+1)) *ᵥ ket (label K j) =
      (-1 : ℂ) ^ (order K j).val • ket (label K j) := phase_word (order K j)

theorem phase_sign {ι : Type*} [DecidableEq ι]
    (hb : 2 ≤ B) (ha : 2 ≤ A) (W : Fin K → Matrix ι ι ℂ) (j : Fin K ⊕ Bool) :
    signedCall (fun i => weight B A K i.val) W j =
      ((-1 : ℂ) ^ (order K j).val) • (Sum.elim W (fun _ => 1) j) := by
  rcases j with i | b
  · rw [signedCall, order_inl, pow_add]
    have hs := weight_sign hb ha i
    rcases neg_one_pow_eq_or ℝ i.val with h | h
    · rw [h, one_mul] at hs
      have h' : (-1 : ℂ) ^ i.val = 1 := by exact_mod_cast h
      simp [h', hs.not_gt]
    · rw [h, neg_one_mul] at hs
      have h' : (-1 : ℂ) ^ i.val = -1 := by exact_mod_cast h
      simp [h', neg_pos.mp hs]
  · cases b <;> simp [signedCall, order_true, order_false]

end CoulombDynamics.Partition.Wall
