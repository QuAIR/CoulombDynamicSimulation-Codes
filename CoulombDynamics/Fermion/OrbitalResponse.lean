module

public import CoulombDynamics.Fermion.TwoBody

/-!
# Orbital form of the first-order response

The antisymmetric state is specified by occupied orbitals `u`. A detecting
observable sends `u j` to `-i` times its companion `v j`, which is zero for
a spectator. The response then reduces to real parts of matrix elements.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate
open CoulombDynamics.Model (Parameters Record Momentum Lattice weight idx phase singleShift)

namespace CoulombDynamics.Fermion

variable {n m g : ℕ}

theorem oriented_sum (A : Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, if i < j then A i j + A j i else 0) =
      ∑ i, ∑ j, if i = j then 0 else A i j := by
  have he (i j : Fin n) :
      (if i < j then A i j + A j i else 0) =
      (if i < j then A i j else 0) + (if i < j then A j i else 0) := by
    split <;> simp
  simp only [he, Finset.sum_add_distrib]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  simp [h, h.ne.symm, h.not_gt]

/-- A matrix element of a single freely conjugated transfer. -/
def transferElement (p : Parameters) (t : ℝ) (v : Lattice)
    (x y : Record m g → ℂ) : ℂ :=
  pair x (rotateOp p t (singleShift v) *ᵥ y)

/-- The pair contribution of a substitution on the first orbital. -/
def collision (p : Parameters) (t : ℝ) (x y z : Record m g → ℂ) : ℂ :=
  ∑ r : Momentum (2*m), (weight p (idx r) : ℂ) *
    (transferElement p t (idx r) x z * transferElement p t (-idx r) y y -
     transferElement p t (idx r) y z * transferElement p t (-idx r) x y)

@[simp] theorem collision_same (p : Parameters) (t : ℝ) (x z : Record m g → ℂ) :
    collision p t x x z = 0 := by simp [collision]

@[simp] theorem collision_zero (p : Parameters) (t : ℝ) (x y : Record m g → ℂ) :
    collision p t x y 0 = 0 := by simp [collision, transferElement]

def fixedContribution (p : Parameters) (t : ℝ) (x z : Record m g → ℂ) : ℂ :=
  ∑ a, (p.charge a : ℂ) * pair x (rotateOp p t (potential p (p.position a)) *ᵥ z)

@[simp] theorem fixedContribution_zero (p : Parameters) (t : ℝ) (x : Record m g → ℂ) :
    fixedContribution p t x 0 = 0 := by simp [fixedContribution]

theorem edgeAmplitude_sum (p : Parameters) (t : ℝ) (X : OrbOp m g)
    {u : Fin n → Record m g → ℂ} (hu : OrthonormalList u) :
    (∑ i, ∑ j, if i = j then 0 else edgeAmplitude p t X i j (slater u) (slater u)) =
      ∑ j, ∑ k, collision p t (u j) (u k) (X *ᵥ u j) := by
  let A := fun r : Momentum (2*m) => rotateOp p t (singleShift (idx r)) * X
  let B := fun r : Momentum (2*m) => rotateOp p t (singleShift (-idx r) : OrbOp m g)
  let f (i j : Fin n) (r : Momentum (2*m)) :=
    if i = j then (0 : ℂ) else pair (slater u) (slot i (A r) (slot j (B r) (slater u)))
  have he (i j : Fin n) : (if i = j then 0 else edgeAmplitude p t X i j (slater u) (slater u)) =
      ∑ r, (weight p (idx r) : ℂ) * f i j r := by
    by_cases h : i = j
    · simp [f, h]
    simp only [f, ite_eq_right h, edgeAmplitude, edge_transfer p t h, pair_sum_right,
      pair_smul_right, A, B, slot_comm (Ne.symm h) _ X, slot_mul]
  simp_rw [he]
  have hswap (F : Fin n → Fin n → Momentum (2*m) → ℂ) :
      (∑ i, ∑ j, ∑ r, F i j r) = ∑ r, ∑ i, ∑ j, F i j r := by
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap (fun i j r => (weight p (idx r) : ℂ) * f i j r)]
  simp only [← Finset.mul_sum, f, hu.two_body, collision]
  rw [hswap (fun j k r => (weight p (idx r) : ℂ) *
    (transferElement p t (idx r) (u j) (X *ᵥ u j) * transferElement p t (-idx r) (u k) (u k) -
     transferElement p t (idx r) (u k) (X *ᵥ u j) * transferElement p t (-idx r) (u j) (u k)))]
  simp only [← Finset.mul_sum, directMinusExchange, A, B, transferElement, Matrix.mulVec_mulVec]

theorem nucleusAmplitude_sum (p : Parameters) (t : ℝ) (X : OrbOp m g)
    {u : Fin n → Record m g → ℂ} (hu : OrthonormalList u) :
    (∑ i, nucleusAmplitude p t X i (slater u) (slater u)) =
      ∑ j, fixedContribution p t (u j) (X *ᵥ u j) := by
  simp only [nucleusAmplitude_eq, fixedContribution]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← Finset.mul_sum, ← pair_sum_right, Matrix.mulVec_mulVec]
  exact congrArg (fun z : ℂ => (p.charge a : ℂ) * z)
    (hu.slater_expectation (rotateOp p t (potential p (p.position a)) * X))

theorem orbital_response (p : Parameters) (t : ℝ) {X : OrbOp m g} (hX : X.IsHermitian)
    {u v : Fin n → Record m g → ℂ} (hu : OrthonormalList u)
    (h : ∀ j, X *ᵥ u j = (-Complex.I) • v j) :
    (response p t X (slater u) (slater u)).re =
      2 * ((∑ j, ∑ k, (collision p t (u j) (u k) (v j)).re) -
        ∑ j, (fixedContribution p t (u j) (v j)).re) := by
  have hc (x y z : Record m g → ℂ) :
      collision p t x y ((-Complex.I) • z) = -Complex.I * collision p t x y z := by
    simp only [collision, transferElement, Matrix.mulVec_smul, pair_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hn (x z : Record m g → ℂ) :
      fixedContribution p t x ((-Complex.I) • z) = -Complex.I * fixedContribution p t x z := by
    simp only [fixedContribution, Matrix.mulVec_smul, pair_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [response_re p t hX, insertion, oriented_sum (fun i j =>
    edgeAmplitude p t X i j (slater u) (slater u)), edgeAmplitude_sum p t X hu,
    nucleusAmplitude_sum p t X hu]
  simp only [h, hc, hn, ← Finset.mul_sum, ← mul_sub]
  simp only [neg_mul,
    Complex.neg_im, Complex.I_mul_im, Complex.sub_re, Complex.re_sum]
  ring

end CoulombDynamics.Fermion
