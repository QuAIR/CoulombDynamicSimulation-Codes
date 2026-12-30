module

public import CoulombDynamics.Fermion.LocalEstimate

/-!
# Summing the local response estimates

There are at most two insertions per pair and one per charge per label.
A common constant controls the transition estimate and the difference
from the unperturbed determinant.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate
open CoulombDynamics.Model (Parameters Record)

namespace CoulombDynamics.Fermion

variable {n m g W C : ℕ}

/-- Sum of the two oriented electron terms and the nuclear terms. -/
def edgeSum (A : Fin n → Fin n → ℂ) (B : Fin n → ℂ) : ℂ :=
  (∑ i, ∑ j, if i < j then A i j + A j i else 0) - ∑ i, B i

theorem edgeSum_sub (A A' : Fin n → Fin n → ℂ) (B B' : Fin n → ℂ) :
    edgeSum A B - edgeSum A' B' = edgeSum (fun i j => A i j - A' i j) (fun i => B i - B' i) := by
  rw [edgeSum, edgeSum, edgeSum, sub_sub_sub_comm]
  congr 1
  · simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split <;> ring
  · rw [Finset.sum_sub_distrib]

theorem edgeSum_le {p : Parameters} (hp : p.Admissible n C)
    (A : Fin n → Fin n → ℂ) (B : Fin n → ℂ) {d : ℝ} (hd : 0 ≤ d)
    (hA : ∀ i j, i ≠ j → ‖A i j‖ ≤ d) (hB : ∀ i, ‖B i‖ ≤ p.total * d) :
    ‖edgeSum A B‖ ≤ n ^ 2 * (2 + (C : ℝ)) * d := by
  have he : ‖∑ i, ∑ j, if i < j then A i j + A j i else 0‖ ≤
      ∑ _i : Fin n, ∑ _j : Fin n, (d + d) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    by_cases h : i < j
    · rw [ite_eq_left h]
      exact (norm_add_le _ _).trans (add_le_add (hA i j h.ne) (hA j i h.ne.symm))
    rw [ite_eq_right h, norm_zero]
    exact add_nonneg hd hd
  have hn : ‖∑ i, B i‖ ≤ ∑ _i : Fin n, ((C : ℝ) * n * d) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (hB i).trans (mul_le_mul_of_nonneg_right hp.2 hd))
  exact (norm_sub_le _ _).trans ((add_le_add he hn).trans_eq (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring))

theorem insertion_eq (p : Parameters) (t : ℝ) (P : OrbOp m g) (ψ φ : State n m g) :
    insertion p t P ψ φ = edgeSum (fun i j => edgeAmplitude p t P i j ψ φ)
      (fun i => nucleusAmplitude p t P i ψ φ) := rfl

def responseScale (p : Parameters) (n C W : ℕ) : ℝ :=
  16 * n ^ 2 * (2 + (C : ℝ)) * localScale p W

theorem responseScale_nonneg (p : Parameters) (n C W : ℕ) :
    0 ≤ responseScale p n C W := by
  have h := localScale_nonneg p W
  unfold responseScale
  positivity

theorem total_nonneg (p : Parameters) : 0 ≤ p.total :=
  Finset.sum_nonneg fun i _ => (p.charge_pos i).le

theorem factor_sqrt_two (r : ℝ) (hr : 0 ≤ r) : Real.sqrt 2 * r ≤ 8 * r := by
  refine mul_le_mul_of_nonneg_right ?_ hr
  exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)

variable {p : Parameters} {P : OrbOp m g}

theorem PacketProjector.insertion_bound (hP : PacketProjector n W P)
    (hp : p.Admissible n C) (hW : 0 < W) (t : ℝ)
    {ψ φ : State n m g} (ha : Alternating ψ) (hb : Alternating φ) :
    ‖insertion p t P ψ φ‖ ≤ responseScale p n C W / 2 *
      Real.sqrt (mass ψ) * Real.sqrt (mass φ) := by
  have hr := localScale_nonneg p W
  rw [insertion_eq]
  refine (edgeSum_le hp _ _ (d := 8 * localScale p W * Real.sqrt (mass ψ) *
    Real.sqrt (mass φ)) (by positivity) ?_ ?_).trans_eq (by unfold responseScale; ring)
  · intro i j hij
    exact (hP.edge_bound hW p t hij ha hb).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (factor_sqrt_two _ hr) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
  intro i
  refine (hP.nucleus_bound hW p t i ha hb).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : localScale p W ≤ 8 * localScale p W) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (total_nonneg _)

theorem PacketProjector.response_bound (hP : PacketProjector n W P)
    (hp : p.Admissible n C) (hW : 0 < W) (t : ℝ)
    {ψ φ : State n m g} (ha : Alternating ψ) (hb : Alternating φ) :
    ‖response p t P ψ φ‖ ≤ responseScale p n C W * Real.sqrt (mass ψ) * Real.sqrt (mass φ) := by
  rw [response_insertion p t hP.hermitian, norm_mul, Complex.norm_I, one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [RCLike.norm_conj]
  exact (add_le_add (hP.insertion_bound hp hW t ha hb)
    (hP.insertion_bound hp hW t hb ha)).trans_eq (by ring)

theorem PacketProjector.insertion_change (hP : PacketProjector n W P)
    (hp : p.Admissible n C) (hW : 0 < W) (t : ℝ)
    {u : Fin n → Record m g → ℂ} (hu : OrthonormalList u)
    {ψ : State n m g} (ha : Alternating ψ) (hψ : mass ψ = 1) (k : Fin n) :
    ‖insertion p t P ψ ψ - insertion p t P (slater u) (slater u)‖ ≤
      responseScale p n C W / 2 * Real.sqrt (miss k (projector u) ψ) := by
  have hr := localScale_nonneg p W
  rw [insertion_eq, insertion_eq, edgeSum_sub]
  refine (edgeSum_le hp _ _
    (d := 8 * localScale p W * Real.sqrt (miss k (projector u) ψ))
    (by positivity) ?_ ?_).trans_eq (by unfold responseScale; ring)
  · exact fun i j hij => hP.edge_change hW p t hij hu ha hψ k
  intro i
  exact (hP.nucleus_change hW p t i hu ha hψ k).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (factor_sqrt_two _ hr) (Real.sqrt_nonneg _)) (total_nonneg _))

theorem PacketProjector.response_change (hP : PacketProjector n W P)
    (hp : p.Admissible n C) (hW : 0 < W) (t : ℝ)
    {u : Fin n → Record m g → ℂ} (hu : OrthonormalList u)
    {ψ : State n m g} (ha : Alternating ψ) (hψ : mass ψ = 1) (k : Fin n) :
    ‖response p t P ψ ψ - response p t P (slater u) (slater u)‖ ≤
      responseScale p n C W * Real.sqrt (miss k (projector u) ψ) := by
  rw [response_insertion p t hP.hermitian, response_insertion p t hP.hermitian, ← mul_sub,
    sub_sub_sub_comm, ← map_sub, norm_mul, Complex.norm_I, one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [RCLike.norm_conj]
  have h := hP.insertion_change hp hW t hu ha hψ k
  exact (add_le_add h h).trans_eq (by ring)

end CoulombDynamics.Fermion
