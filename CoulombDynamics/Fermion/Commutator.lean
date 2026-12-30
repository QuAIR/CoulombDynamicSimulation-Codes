module

public import CoulombDynamics.Fermion.Kernel

/-!
# Local form of the orbital response

Expand the commutator in the two arguments of a matrix element. Terms on
disjoint labels cancel exactly, leaving only one insertion per endpoint of
an electronic edge and one per fixed-source term.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate
open CoulombDynamics.Model (Parameters Config interactionPotential)

namespace CoulombDynamics.Fermion

variable {n m g : ℕ}

abbrev State (n m g : ℕ) := Config n m g → ℂ

/-- Matrix element of the Heisenberg derivative of the one-body observable. -/
def response (p : Parameters) (t : ℝ) (X : OrbOp m g) (ψ φ : State n m g) : ℂ :=
  Complex.I * (pair (interactionPotential p t *ᵥ ψ) (liftOne X φ) -
    pair (liftOne X ψ) (interactionPotential p t *ᵥ φ))

def edgeAmplitude (p : Parameters) (t : ℝ) (X : OrbOp m g) (i j : Fin n)
    (ψ φ : State n m g) : ℂ :=
  pair ψ (edge p t i j (slot i X φ))

def nucleusAmplitude (p : Parameters) (t : ℝ) (X : OrbOp m g) (i : Fin n)
    (ψ φ : State n m g) : ℂ :=
  pair ψ (nucleus p t i (slot i X φ))

/-- The part with the one-body test inserted to the right of each local kernel. -/
def insertion (p : Parameters) (t : ℝ) (X : OrbOp m g) (ψ φ : State n m g) : ℂ :=
  (∑ i : Fin n, ∑ j : Fin n, if i < j then
    edgeAmplitude p t X i j ψ φ + edgeAmplitude p t X j i ψ φ else 0) -
    ∑ i, nucleusAmplitude p t X i ψ φ

theorem edge_adjoint (p : Parameters) (t : ℝ) (i j : Fin n) (ψ φ : State n m g) :
    pair (edge p t i j ψ) φ = pair ψ (edge p t i j φ) := by
  unfold edge
  conv_rhs =>
    rw [pair_mulVec_adj, Model.free_star, neg_neg, pair_mulVec_adj,
      (Model.pair_hermitian p i j).eq, pair_mulVec_adj, Model.free_star]

theorem nucleus_adjoint (p : Parameters) (t : ℝ) (i : Fin n) (ψ φ : State n m g) :
    pair (nucleus p t i ψ) φ = pair ψ (nucleus p t i φ) := by
  unfold nucleus
  conv_rhs =>
    rw [pair_mulVec_adj, Model.free_star, neg_neg, pair_mulVec_adj,
      (Model.nuclear_hermitian p i).eq, pair_mulVec_adj, Model.free_star]

theorem edge_disjoint (p : Parameters) (t : ℝ) (X : OrbOp m g)
    {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (ψ : State n m g) :
    slot k X (edge p t i j ψ) = edge p t i j (slot k X ψ) := by
  simp only [edge_frame p t hij, frameTest, slot_sum, slot_comm hki, slot_comm hkj]

theorem nucleus_disjoint (p : Parameters) (t : ℝ) (X : OrbOp m g)
    {i k : Fin n} (hki : k ≠ i) (ψ : State n m g) :
    slot k X (nucleus p t i ψ) = nucleus p t i (slot k X ψ) := by
  simp only [nucleus_frame, slot_sum, slot_smul, slot_comm hki]

theorem edge_response (p : Parameters) (t : ℝ) {X : OrbOp m g} (hX : X.IsHermitian)
    {i j : Fin n} (hij : i ≠ j) (ψ φ : State n m g) :
    pair (edge p t i j ψ) (liftOne X φ) - pair (liftOne X ψ) (edge p t i j φ) =
      (edgeAmplitude p t X i j ψ φ + edgeAmplitude p t X j i ψ φ) -
      conj (edgeAmplitude p t X i j φ ψ + edgeAmplitude p t X j i φ ψ) := by
  simp only [liftOne, pair_sum_right, pair_sum_left, ← Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  have hz : ∑ k ∈ (Finset.univ.erase i).erase j,
      (pair (edge p t i j ψ) (slot k X φ) - pair (slot k X ψ) (edge p t i j φ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [pair_slot, hX.eq, edge_disjoint _ _ _ hij hki hkj, edge_adjoint, sub_self]
  rw [hz, add_zero]
  simp only [edgeAmplitude, edge_swap p t j i, map_add, pair_conj, edge_adjoint]
  ring

theorem nucleus_response (p : Parameters) (t : ℝ) {X : OrbOp m g} (hX : X.IsHermitian)
    (i : Fin n) (ψ φ : State n m g) :
    pair (nucleus p t i ψ) (liftOne X φ) - pair (liftOne X ψ) (nucleus p t i φ) =
      nucleusAmplitude p t X i ψ φ - conj (nucleusAmplitude p t X i φ ψ) := by
  simp only [liftOne, pair_sum_right, pair_sum_left, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp only [nucleusAmplitude, pair_conj, nucleus_adjoint]
  · intro k _ hki
    rw [pair_slot, hX.eq, nucleus_disjoint _ _ _ hki, nucleus_adjoint, sub_self]
  · simp

theorem response_insertion (p : Parameters) (t : ℝ) {X : OrbOp m g} (hX : X.IsHermitian)
    (ψ φ : State n m g) :
    response p t X ψ φ = Complex.I * (insertion p t X ψ φ - conj (insertion p t X φ ψ)) := by
  rw [response, insertion, insertion, interaction_expand, interaction_expand,
    pair_sub_left, pair_sub_right, map_sub]
  conv_lhs => rhs; rw [sub_sub_sub_comm]
  conv_rhs => rhs; rw [sub_sub_sub_comm]
  simp only [pair_sum_left, pair_sum_right, map_sum]
  congr 2
  · simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp only [ite_eq_left h, edge_response p t hX h.ne]
    simp [h]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => nucleus_response p t hX i ψ φ

theorem response_re (p : Parameters) (t : ℝ) {X : OrbOp m g} (hX : X.IsHermitian)
    (ψ : State n m g) :
    (response p t X ψ ψ).re = -2 * (insertion p t X ψ ψ).im := by
  rw [response_insertion p t hX]
  simp
  ring

end CoulombDynamics.Fermion
