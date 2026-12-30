module

public import CoulombDynamics.Model.Translation

/-!
# The plane-wave Hamiltonian

The pair interaction is first written with unordered pairs. Reversal of
the transfer vector makes each pair interaction symmetric in its labels,
giving an equivalent ordered-pair formula useful for exchange symmetry.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Model

open Matrix
open scoped ComplexConjugate

variable {n m g : ℕ}

def kinetic (p : Parameters) (x : Config n m g) : ℝ :=
  (2 * Real.pi ^ 2 / p.side ^ 2) * ∑ i, sq (idx (x i).1)

/-- The zero Fourier mode is omitted. -/
def weight (p : Parameters) (v : Lattice) : ℝ :=
  if v = 0 then 0 else 1 / (Real.pi * p.side * sq v)

def phase (v : Lattice) (y : Fin 3 → ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((∑ k, (v k : ℝ) * y k : ℝ) : ℂ))

/-- The source sign is included in the potential below. -/
def sourceCoeff (p : Parameters) (v : Lattice) : ℂ :=
  ∑ a, (p.charge a : ℂ) * phase v (p.position a)

@[simp] theorem weight_zero (p : Parameters) : weight p 0 = 0 := by simp [weight]

@[simp] theorem weight_neg (p : Parameters) (v : Lattice) :
    weight p (-v) = weight p v := by simp [weight]

theorem weight_pos (p : Parameters) {v : Lattice} (h : v ≠ 0) :
    0 < weight p v := by
  rw [weight, ite_eq_right h]
  exact one_div_pos.mpr (mul_pos (mul_pos Real.pi_pos p.side_pos) (sq_pos h))

theorem phase_neg (v : Lattice) (y : Fin 3 → ℝ) :
    phase (-v) y = conj (phase v y) := by
  rw [phase, phase, ← Complex.exp_conj]
  congr 1
  simp [neg_mul, Finset.sum_neg_distrib, map_ofNat]

theorem sourceCoeff_neg (p : Parameters) (v : Lattice) :
    sourceCoeff p (-v) = conj (sourceCoeff p v) := by
  simp [sourceCoeff, map_sum, phase_neg]

/-- The contribution of one electron pair at fixed transfer. -/
def pairTerm (p : Parameters) (i j : Fin n) (v : Lattice) : Op n m g :=
  (weight p v : ℂ) • shift (kick i v - kick j v)

def nuclearTerm (p : Parameters) (i : Fin n) (v : Lattice) : Op n m g :=
  ((weight p v : ℂ) * sourceCoeff p v) • shift (kick i v)

/-- Sum over the physical transfer cube with the zero term annihilated. -/
def pair (p : Parameters) (i j : Fin n) : Op n m g :=
  ∑ r : Momentum (2*m), pairTerm p i j (idx r)

def nuclear (p : Parameters) (i : Fin n) : Op n m g :=
  ∑ r : Momentum (2*m), nuclearTerm p i (idx r)

/-- Diagonal free Hamiltonian. -/
def A (p : Parameters) : Op n m g :=
  Matrix.diagonal (fun x => (kinetic p x : ℂ))

def electron (p : Parameters) : Op n m g :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then pair p i j else 0

def V (p : Parameters) : Op n m g :=
  electron p - ∑ i : Fin n, nuclear p i

/-- The finite Hamiltonian of equation H. -/
def H (p : Parameters) : Op n m g := A p + V p

@[simp] theorem pairTerm_zero (p : Parameters) (i j : Fin n) :
    (pairTerm p i j 0 : Op n m g) = 0 := by simp [pairTerm]

@[simp] theorem nuclearTerm_zero (p : Parameters) (i : Fin n) :
    (nuclearTerm p i 0 : Op n m g) = 0 := by simp [nuclearTerm]

theorem pairTerm_star (p : Parameters) (i j : Fin n) (v : Lattice) :
    (pairTerm p i j v : Op n m g)ᴴ = pairTerm p i j (-v) := by
  simp only [pairTerm, conjTranspose_smul, shift_star, Complex.star_def,
    Complex.conj_ofReal, weight_neg, kick_neg, neg_sub, neg_sub_neg]

theorem nuclearTerm_star (p : Parameters) (i : Fin n) (v : Lattice) :
    (nuclearTerm p i v : Op n m g)ᴴ = nuclearTerm p i (-v) := by
  simp [nuclearTerm, shift_star, sourceCoeff_neg]

theorem sum_reverse {α : Type*} [AddCommMonoid α] (m : ℕ) (F : Lattice → α) :
    (∑ r : Momentum m, F (-idx r)) = ∑ r : Momentum m, F (idx r) := by
  have h := Equiv.sum_comp (reverseEquiv m) (fun r => F (idx r))
  simpa only [reverseEquiv, Equiv.coe_fn_mk, idx_reverse] using h

theorem pair_symm (p : Parameters) (i j : Fin n) :
    (pair p i j : Op n m g) = pair p j i := by
  unfold pair
  rw [← sum_reverse (2*m) (pairTerm (m := m) (g := g) p i j)]
  simp only [pairTerm, weight_neg, kick_neg, neg_sub_neg]

theorem pair_hermitian (p : Parameters) (i j : Fin n) :
    (pair p i j : Op n m g).IsHermitian := by
  rw [IsHermitian, pair, conjTranspose_sum]
  simp_rw [pairTerm_star]
  exact sum_reverse _ _

theorem nuclear_hermitian (p : Parameters) (i : Fin n) :
    (nuclear p i : Op n m g).IsHermitian := by
  rw [IsHermitian, nuclear, conjTranspose_sum]
  simp_rw [nuclearTerm_star]
  exact sum_reverse _ _

theorem A_hermitian (p : Parameters) : (A p : Op n m g).IsHermitian := by
  simp [IsHermitian, A, diagonal_conjTranspose]

theorem electron_hermitian (p : Parameters) : (electron p : Op n m g).IsHermitian := by
  simp [IsHermitian, electron, conjTranspose_sum, apply_ite Matrix.conjTranspose,
    fun i j => (pair_hermitian (m := m) (g := g) p i j).eq]

theorem V_hermitian (p : Parameters) : (V p : Op n m g).IsHermitian := by
  apply (electron_hermitian p).sub
  simp only [IsHermitian, conjTranspose_sum, fun i => (nuclear_hermitian (m := m) (g := g) p i).eq]

theorem H_hermitian (p : Parameters) : (H p : Op n m g).IsHermitian :=
  (A_hermitian p).add (V_hermitian p)

end CoulombDynamics.Model
