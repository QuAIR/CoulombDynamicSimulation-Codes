module

public import CoulombDynamics.Fermion.Commutator

/-!
# Local Coulomb response estimates

The test projector is specified by an orthonormal list of narrow orbitals.
Both bounds follow from the exact finite-frame kernel evaluated at the
same time in the interaction picture.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open CoulombDynamics.Model (Parameters Record)

namespace CoulombDynamics.Fermion

variable {n m g W : ℕ}

/-- Projection onto at most `n` orbitals, each supported in at most two packets. -/
def PacketProjector (n W : ℕ) (P : OrbOp m g) : Prop :=
  ∃ k : ℕ, k ≤ n ∧ ∃ u : Fin k → Record m g → ℂ,
    OrthonormalList u ∧ (∀ i, Narrow W (u i)) ∧ projector u = P

def localScale (p : Parameters) (W : ℕ) : ℝ := 34 * W / p.side

theorem localScale_nonneg (p : Parameters) (W : ℕ) : 0 ≤ localScale p W :=
  div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) p.side_pos.le

theorem PacketProjector.hermitian {P : OrbOp m g} (hP : PacketProjector n W P) :
    P.IsHermitian := by
  obtain ⟨_, _, u, _, _, rfl⟩ := hP
  exact projector_adj u

theorem PacketProjector.hs_bound {P : OrbOp m g} (hP : PacketProjector n W P)
    (hW : 0 < W) (p : Parameters) (t : ℝ) (y : Fin 3 → ℝ) :
    hsSq (rotateOp p t (potential p y) * P) ≤ Fintype.card (Fin n) * localScale p W ^ 2 := by
  obtain ⟨k, hk, u, hu, hs, rfl⟩ := hP
  exact potential_hsSq p y t hu hs hW (by simpa using hk)

theorem PacketProjector.edge_bound {P : OrbOp m g} (hP : PacketProjector n W P)
    (hW : 0 < W) (p : Parameters) (t : ℝ) {i j : Fin n} (hij : i ≠ j)
    {ψ φ : State n m g} (ha : Alternating ψ) (hb : Alternating φ) :
    ‖edgeAmplitude p t P i j ψ φ‖ ≤
      Real.sqrt 2 * localScale p W * Real.sqrt (mass ψ) * Real.sqrt (mass φ) := by
  let i' : Remaining j := ⟨i, hij⟩
  rw [edgeAmplitude, edge_slot p t hij, pair_frameTest j i']
  exact (freeFrame_identity p t m g).branch_norm j i'
    (fun _ => ha.conditioned _ _) (fun _ => hb.conditioned _ _)
    (localScale_nonneg _ _) (fun k => hP.hs_bound hW p t (gridPoint k.1))

theorem PacketProjector.edge_change {P : OrbOp m g} (hP : PacketProjector n W P)
    (hW : 0 < W) (p : Parameters) (t : ℝ) {i j : Fin n} (hij : i ≠ j)
    {u : Fin n → Record m g → ℂ} (hu : OrthonormalList u)
    {ψ : State n m g} (ha : Alternating ψ) (hψ : mass ψ = 1) (k : Fin n) :
    ‖edgeAmplitude p t P i j ψ ψ - edgeAmplitude p t P i j (slater u) (slater u)‖ ≤
      8 * localScale p W * Real.sqrt (miss k (projector u) ψ) := by
  rw [edgeAmplitude, edgeAmplitude, edge_slot p t hij, edge_slot p t hij,
    hu.miss_eq_of_alternating ha k j]
  exact ((freeFrame_identity p t m g).two_record hij hu ha hψ
    (X := fun a => rotatedPotential p t a * P) (localScale_nonneg _ _)
    (fun a => hP.hs_bound hW p t (gridPoint a.1))).2

theorem nucleusAmplitude_eq (p : Parameters) (t : ℝ) (P : OrbOp m g) (i : Fin n)
    (ψ φ : State n m g) :
    nucleusAmplitude p t P i ψ φ =
      ∑ a, (p.charge a : ℂ) * pair ψ
        (slot i (rotateOp p t (potential p (p.position a)) * P) φ) := by
  simp only [nucleusAmplitude, nucleus_frame, pair_sum_right, pair_smul_right, slot_mul]

theorem norm_charge_sum (p : Parameters) (f : Fin p.sources → ℂ) {B : ℝ}
    (hf : ∀ a, ‖f a‖ ≤ B) :
    ‖∑ a, (p.charge a : ℂ) * f a‖ ≤ p.total * B := by
  rw [Model.Parameters.total, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.charge_pos a).le]
  exact mul_le_mul_of_nonneg_left (hf a) (p.charge_pos a).le

theorem PacketProjector.nucleus_bound {P : OrbOp m g} (hP : PacketProjector n W P)
    (hW : 0 < W) (p : Parameters) (t : ℝ) (i : Fin n)
    {ψ φ : State n m g} (ha : Alternating ψ) (hb : Alternating φ) :
    ‖nucleusAmplitude p t P i ψ φ‖ ≤
      p.total * (localScale p W * Real.sqrt (mass ψ) * Real.sqrt (mass φ)) := by
  rw [nucleusAmplitude_eq]
  apply norm_charge_sum
  intro a
  have hr := localScale_nonneg p W
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (mass_nonneg _), Real.sq_sqrt (mass_nonneg _)]
  exact ha.transition_bound hb i _ (hP.hs_bound hW p t _)

theorem PacketProjector.nucleus_change {P : OrbOp m g} (hP : PacketProjector n W P)
    (hW : 0 < W) (p : Parameters) (t : ℝ) (i : Fin n)
    {u : Fin n → Record m g → ℂ} (hu : OrthonormalList u)
    {ψ : State n m g} (ha : Alternating ψ) (hψ : mass ψ = 1) (k : Fin n) :
    ‖nucleusAmplitude p t P i ψ ψ - nucleusAmplitude p t P i (slater u) (slater u)‖ ≤
      p.total * (Real.sqrt 2 * localScale p W * Real.sqrt (miss k (projector u) ψ)) := by
  rw [nucleusAmplitude_eq, nucleusAmplitude_eq, ← Finset.sum_sub_distrib,
    hu.miss_eq_of_alternating ha k i]
  simp only [← mul_sub]
  apply norm_charge_sum
  intro a
  exact (ha.one_record hψ hu i _ (localScale_nonneg _ _) (hP.hs_bound hW p t _)).2

end CoulombDynamics.Fermion
