module

public import CoulombDynamics.Fermion.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# One-particle operators on labelled records

The slot action uses ordinary functions for amplitudes. In particular, restricting
a record index or substituting a new momentum does not require a tensor reindexing.
All scalar products here are the unweighted Hilbert space scalar product.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace CoulombDynamics.Fermion

variable {ι κ R : Type*}

/-- The scalar product of two amplitude functions. -/
def pair [Fintype ι] (f g : ι → ℂ) : ℂ := ∑ i, conj (f i) * g i

section Pair

variable [Fintype ι]

theorem pair_eq_dot (f g : ι → ℂ) : pair f g = star f ⬝ᵥ g := rfl

theorem pair_euclidean (f g : ι → ℂ) :
    pair f g = inner ℂ (WithLp.toLp 2 f) (WithLp.toLp 2 g) := by
  simp [pair, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

theorem pair_conj (f g : ι → ℂ) : conj (pair f g) = pair g f := by
  simp [pair, mul_comm]

@[simp] theorem pair_zero_left (f : ι → ℂ) : pair 0 f = 0 := by simp [pair]

@[simp] theorem pair_zero_right (f : ι → ℂ) : pair f 0 = 0 := by simp [pair]

theorem pair_neg_left (f g : ι → ℂ) : pair (-f) g = -pair f g := by
  simp [pair]

theorem pair_neg_right (f g : ι → ℂ) : pair f (-g) = -pair f g := by
  simp [pair]

theorem pair_add_left (f g h : ι → ℂ) : pair (f + g) h = pair f h + pair g h := by
  simp [pair, add_mul, Finset.sum_add_distrib]

theorem pair_add_right (f g h : ι → ℂ) : pair f (g + h) = pair f g + pair f h := by
  simp [pair, mul_add, Finset.sum_add_distrib]

theorem pair_sub_left (f g h : ι → ℂ) : pair (f - g) h = pair f h - pair g h := by
  simp [pair, sub_mul, Finset.sum_sub_distrib]

theorem pair_sub_right (f g h : ι → ℂ) : pair f (g - h) = pair f g - pair f h := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

theorem pair_smul_left (c : ℂ) (f g : ι → ℂ) : pair (c • f) g = conj c * pair f g := by
  simp [pair, mul_assoc, Finset.mul_sum]

theorem pair_smul_right (c : ℂ) (f g : ι → ℂ) : pair f (c • g) = c * pair f g := by
  simp [pair, Finset.mul_sum, mul_left_comm]

theorem pair_sum_left (s : Finset R) (f : R → ι → ℂ) (g : ι → ℂ) :
    pair (∑ i ∈ s, f i) g = ∑ i ∈ s, pair (f i) g := by
  simp only [pair, Finset.sum_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pair_sum_right (s : Finset R) (f : ι → ℂ) (g : R → ι → ℂ) :
    pair f (∑ i ∈ s, g i) = ∑ i ∈ s, pair f (g i) := by
  simp only [pair, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem pair_self (f : ι → ℂ) : pair f f = (‖WithLp.toLp 2 f‖ : ℂ) ^ 2 := by
  rw [pair_euclidean, inner_self_eq_norm_sq_to_K]
  rfl

theorem pair_self_re (f : ι → ℂ) : (pair f f).re = ‖WithLp.toLp 2 f‖ ^ 2 := by
  rw [pair_self]
  norm_cast

theorem pair_self_nonneg (f : ι → ℂ) : 0 ≤ (pair f f).re :=
  (pair_self_re f).symm ▸ sq_nonneg _

theorem pair_eq_zero (f : ι → ℂ) : pair f f = 0 ↔ f = 0 := by
  rw [pair_self]
  simp

theorem pair_reindex [Fintype κ] (e : κ ≃ ι) (f g : ι → ℂ) :
    pair (f ∘ e) (g ∘ e) = pair f g :=
  Fintype.sum_equiv e _ _ fun _ => rfl

end Pair

section Slot

variable [DecidableEq R] [Fintype ι]

theorem slot_smul (i : R) (X : Matrix ι ι ℂ) (c : ℂ) (ψ : (R → ι) → ℂ) :
    slot i X (c • ψ) = c • slot i X ψ := by
  funext x
  simp [slot, Finset.mul_sum, mul_left_comm]

theorem slot_sub (i : R) (X : Matrix ι ι ℂ) (ψ φ : (R → ι) → ℂ) :
    slot i X (ψ - φ) = slot i X ψ - slot i X φ := by
  funext x
  simp [slot, mul_sub, Finset.sum_sub_distrib]

theorem slot_sum (i : R) (X : Matrix ι ι ℂ) (s : Finset κ) (ψ : κ → (R → ι) → ℂ) :
    slot i X (∑ j ∈ s, ψ j) = ∑ j ∈ s, slot i X (ψ j) := by
  funext x
  simp only [slot, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem slot_mul (i : R) (X Y : Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) :
    slot i (X * Y) ψ = slot i X (slot i Y ψ) := by
  funext x
  simp only [slot, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Function.update_self,
    Function.update_idem, mul_assoc]
  rw [Finset.sum_comm]

@[simp] theorem slot_one [DecidableEq ι] (i : R) (ψ : (R → ι) → ℂ) :
    slot i 1 ψ = ψ := by
  funext x
  simp [slot, Matrix.one_apply]

theorem slot_comm {i j : R} (hij : i ≠ j) (X Y : Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) :
    slot i X (slot j Y ψ) = slot j Y (slot i X ψ) := by
  funext x
  simp only [slot, Function.update_of_ne hij, Function.update_of_ne hij.symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Function.update_comm hij, mul_left_comm]

variable [Fintype R]

/-- Exchange a dummy summation index with one of the input labels. -/
def exchange (i : R) : ((R → ι) × ι) ≃ ((R → ι) × ι) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

theorem pair_slot (i : R) (X : Matrix ι ι ℂ) (ψ φ : (R → ι) → ℂ) :
    pair ψ (slot i X φ) = pair (slot i Xᴴ ψ) φ := by
  simp only [pair, slot, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (exchange i) _ _ fun ⟨x, y⟩ => ?_
  simp [exchange, mul_comm, mul_left_comm, mul_assoc]

theorem pair_liftOne (X : Matrix ι ι ℂ) (ψ φ : (R → ι) → ℂ) :
    pair ψ (liftOne X φ) = pair (liftOne Xᴴ ψ) φ := by
  simp [liftOne, pair_sum_left, pair_sum_right, pair_slot]

end Slot

end CoulombDynamics.Fermion
