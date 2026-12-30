module

public import CoulombDynamics.Returns.Measurement
public import CoulombDynamics.Returns.Labelled

/-!
# Distinguishing two ideal endpoints on untouched wires

The relevant distance is measured on the original record subsystem.
The circuit's two joint states may have unrelated workspace marginals.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Matrix Fermion Execution

theorem total_variation_bound {ι : Type*} [Fintype ι] (v p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ((∑ i, v i * p i) - ∑ i, v i * q i)^2 ≤
      (∑ i, |p i - q i|) * ((∑ i, v i^2 * p i) + ∑ i, v i^2 * q i) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => abs_nonneg _
  · exact fun i _ => add_nonneg (mul_nonneg (sq_nonneg _) (hp i)) (mul_nonneg (sq_nonneg _) (hq i))
  intro i _
  have hab : |p i - q i| ≤ p i + q i := by
    have := hp i
    have := hq i
    rw [abs_le]
    constructor <;> linarith
  rw [← mul_sub, ← mul_add, mul_pow, ← sq_abs (p i - q i), sq |p i - q i|]
  exact (le_of_eq (by ring : v i ^ 2 * (|p i - q i| * |p i - q i|) =
    |p i - q i| * (v i ^ 2 * |p i - q i|))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab (sq_nonneg _)) (abs_nonneg _))

variable {D W R : Type}
variable [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]

theorem moment_test (e : D ↪ W) {A : Operator D} (ha : A.IsHermitian)
    (ψ φ : Bits W → ℂ) (δ : ℝ)
    (h : ∀ B : Operator D, B ∈ unitaryGroup _ ℂ →
      (pair ψ (place e B *ᵥ ψ) - pair φ (place e B *ᵥ φ)).re ≤ δ) :
    ((pair ψ (place e A *ᵥ ψ)).re - (pair φ (place e A *ᵥ φ)).re)^2 ≤
      δ * (mass (place e A *ᵥ ψ) + mass (place e A *ᵥ φ)) := by
  have hm (χ : Bits W → ℂ) : (pair χ (place e A *ᵥ χ)).re =
      ∑ i, ha.eigenvalues i * probabilities e ha.eigenvectorUnitary χ i := by
    exact (congrArg (fun X => (pair χ (place e X *ᵥ χ)).re) (spectral_form ha)).trans
      (probabilities_test _ _ _ _)
  rw [hm, hm, probabilities_square e ha, probabilities_square e ha]
  refine (total_variation_bound _ _ _ (probabilities_nonneg _ _ _)
    (probabilities_nonneg _ _ _)).trans ?_
  apply mul_le_mul_of_nonneg_right (probabilities_l1 e ha.eigenvectorUnitary.property ψ φ δ h)
  exact add_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
    (probabilities_nonneg _ _ _ _)) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (probabilities_nonneg _ _ _ _))

theorem interval_test [Fintype R] [DecidableEq R]
    (p : Program W) (e : R ↪ D) (d : D ↪ W)
    (hp : ∀ i, e.trans d i ∉ Program.support p)
    (x u v : Bits W → ℂ) {ε : ℝ}
    (hs : distance d x u ≤ ε) (ht : distance d (Program.eval p *ᵥ x) v ≤ ε)
    (B : Operator R) (hB : B ∈ unitaryGroup _ ℂ) :
    (pair v (place (e.trans d) B *ᵥ v) - pair u (place (e.trans d) B *ᵥ u)).re ≤ 4 * ε := by
  have h₁ := (test_le_distance d x u (place_unitary e hB)).trans
    (mul_le_mul_of_nonneg_left hs zero_le_two)
  have ht' : distance d v (Program.eval p *ᵥ x) ≤ ε := by rw [distance_symm]; exact ht
  have h₂ := (test_le_distance d v (Program.eval p *ᵥ x) (place_unitary e hB)).trans
    (mul_le_mul_of_nonneg_left ht' zero_le_two)
  rw [place_trans, Complex.sub_re] at h₁ h₂
  rw [mulVec_mulVec, (Program.avoids_commute p _ hp B).eq, ← mulVec_mulVec,
    pair_unitary (Program.unitary p)] at h₂
  rw [Complex.sub_re]
  linarith

variable {n : ℕ} {ι : Type} [Fintype ι]

theorem untouched_test (e : ι ↪ Bits D) (p : Program (Wires n D W))
    (x : Bits (Wires n D W) → ℂ) (u v : (Fin n → ι) → ℂ) {ε : ℝ}
    (hs : distance (dataWires n D W) x (encode (initial n W e) *ᵥ u) ≤ ε)
    (ht : distance (dataWires n D W) (Program.eval p *ᵥ x)
      (encode (initial n W e) *ᵥ v) ≤ ε)
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    let s := p.untouchedRecords
    ((pair v (sample s X v)).re - (pair u (sample s X u)).re)^2 ≤
      4 * ε * (mass (sample s X v) + mass (sample s X u)) := by
  let s := p.untouchedRecords
  have h := moment_test ((groupWires D s).trans (dataWires n D W))
    (test_hermitian e s hX) (encode (initial n W e) *ᵥ v) (encode (initial n W e) *ᵥ u)
    (4 * ε) (interval_test p _ _ (no_touch p) x _ _ hs ht)
  simp only [test_action, mass, pair_encode] at h
  exact h

end CoulombDynamics.Returns
