module

public import CoulombDynamics.Model.Physics
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Exchange symmetry of the actual finite Hamiltonian

Reindexing acts on the full records, including the spin label. The argument
uses the symmetry of a pair after summing the two orientations of transfer.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Model

open Matrix
open scoped Matrix.Norms.Operator

variable {n m g : ℕ}

def relabel (π : Equiv.Perm (Fin n)) : Equiv.Perm (Config n m g) :=
  Equiv.arrowCongr π (Equiv.refl _)

def permOp (π : Equiv.Perm (Fin n)) : Op n m g ≃ₐ[ℂ] Op n m g :=
  Matrix.reindexAlgEquiv ℂ ℂ (relabel π)

theorem permOp_apply (π : Equiv.Perm (Fin n)) (B : Op n m g) (x y : Config n m g) :
    permOp π B x y = B (x ∘ π) (y ∘ π) := rfl

theorem permOp_exp (π : Equiv.Perm (Fin n)) (B : Op n m g) :
    permOp π (NormedSpace.exp B) = NormedSpace.exp (permOp π B) := by
  apply NormedSpace.map_exp
  exact (permOp π).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional

theorem permOp_shift (π : Equiv.Perm (Fin n)) (d : Fin n → Lattice) :
    permOp π (shift d : Op n m g) = shift (d ∘ π.symm) :=
  Matrix.ext (shift_permute π d)

theorem permOp_pair (p : Parameters) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    permOp π (pair p i j : Op n m g) = pair p (π i) (π j) := by
  simp only [pair, pairTerm, map_sum, map_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg (fun M : Op n m g => (weight p (idx r) : ℂ) • M)
    (Matrix.ext (shift_pair_permute π _ i j))

theorem permOp_nuclear (p : Parameters) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    permOp π (nuclear p i : Op n m g) = nuclear p (π i) := by
  simp only [nuclear, nuclearTerm, map_sum, map_smul, permOp_shift, kick_permute]

theorem kinetic_permute (p : Parameters) (π : Equiv.Perm (Fin n)) (x : Config n m g) :
    kinetic p (x ∘ π) = kinetic p x := by
  unfold kinetic
  exact congrArg _ (Equiv.sum_comp π (fun i => sq (idx (x i).1)))

theorem permOp_A (p : Parameters) (π : Equiv.Perm (Fin n)) :
    permOp π (A p : Op n m g) = A p := by
  ext x y
  have h : x ∘ π = y ∘ π ↔ x = y :=
    (relabel (m := m) (g := g) π).symm.injective.eq_iff
  simp only [permOp_apply, A, diagonal_apply, kinetic_permute, h]

theorem ordered_pairs (p : Parameters) :
    (electron p : Op n m g) + electron p =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else pair p i j := by
  unfold electron
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt, pair_symm p j i]

theorem permOp_electron (p : Parameters) (π : Equiv.Perm (Fin n)) :
    permOp π (electron p : Op n m g) = electron p := by
  let f (i j : Fin n) : Op n m g := if i = j then 0 else pair p i j
  have equiv : ∀ i j, permOp π (f i j) = f (π i) (π j) := by
    intro i j
    by_cases h : i = j <;> simp [f, h, permOp_pair]
  have hh : permOp π (electron p + electron p : Op n m g) = electron p + electron p := by
    rw [ordered_pairs]
    change permOp π (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f i j
    simp only [map_sum, equiv]
    simp_rw [fun i => Equiv.sum_comp π (f (π i))]
    exact Equiv.sum_comp π (fun i => ∑ j, f i j)
  rw [map_add] at hh
  ext x y
  have h := congrArg (fun B : Op n m g => B x y) hh
  change (permOp π (electron p : Op n m g)) x y + (permOp π (electron p : Op n m g)) x y =
    (electron p : Op n m g) x y + (electron p : Op n m g) x y at h
  rw [← two_mul, ← two_mul] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h

theorem permOp_V (p : Parameters) (π : Equiv.Perm (Fin n)) :
    permOp π (V p : Op n m g) = V p := by
  simp only [V, map_sub, permOp_electron, map_sum, permOp_nuclear,
    Equiv.sum_comp π (fun i => (nuclear p i : Op n m g))]

theorem permOp_H (p : Parameters) (π : Equiv.Perm (Fin n)) :
    permOp π (H p : Op n m g) = H p := by
  rw [H, map_add, permOp_A, permOp_V]

/-- Transport a vector with any specified exchange sign. -/
theorem mulVec_exchange (B : Op n m g) (π : Equiv.Perm (Fin n))
    (hB : permOp π B = B) (v : Config n m g → ℂ) (a : ℂ)
    (hv : ∀ x, v (x ∘ π) = a * v x) (x : Config n m g) :
    (B *ᵥ v) (x ∘ π) = a * (B *ᵥ v) x := by
  change ∑ y, B (x ∘ π) y * v y = a * ∑ y, B x y * v y
  rw [← Equiv.sum_comp (relabel π).symm (fun y => B (x ∘ π) y * v y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change B (x ∘ π) (y ∘ π) * v (y ∘ π) = _
  rw [← permOp_apply π B x y, hB, hv]
  ring

end CoulombDynamics.Model
