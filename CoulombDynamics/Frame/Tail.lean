module

public import CoulombDynamics.Frame.Scale

/-!
# A quantitative frame approximation for the Coulomb Hamiltonian

The bound is in the induced Euclidean norm and is independent of the
Fock-space dimension. The final bare interaction contributes a separate
term proportional to the momentum cutoff.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

theorem cutoff_nonnegative (p : Parameters) (m : ℕ) : 0 ≤ p.cutoff m :=
  div_nonneg (Nat.cast_nonneg _) p.side_pos.le

theorem history_factor {N m J q : ℕ} {D : ℝ} (hD : 1 ≤ D)
    (hr : errorRatio N m J q D ≤ 1) :
    q * (((q : ℝ) + 1)^q * (2 * N * D^2 * (decay N m J q D)^(q + 1))) ≤
      2 * N * D^2 * (errorRatio N m J q D)^q := by
  have hd := decay_nonneg N m J q (zero_le_one.trans hD)
  have he := hd.trans (decay_le_ratio N m J q (zero_le_one.trans hD))
  calc
    _ ≤ ((q : ℝ) + 1) * (((q : ℝ) + 1)^q * (2 * N * D^2 * (decay N m J q D)^(q + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * N * D^2 * (errorRatio N m J q D)^(q + 1) := by
      rw [← decay_mul, mul_pow, pow_succ' _ q]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he hr (by omega)) (by positivity)

def truncationFactor (N : ℕ) (Λ D : ℝ) : ℝ :=
  2 * N * D^2 + 208 * (N : ℝ)^3 * Λ

variable {n m g : ℕ} {σ : Type*} [Fintype σ] (p : Parameters) (S : Charges σ)

theorem potential_bare_bound :
    EntryBound (potential p S : Op n m g) (52 * (recordCount n σ : ℝ)^2 * p.cutoff m) := by
  apply (EntryBound.sum_const (s := Finset.univ) (Z := collision p S)
    (fun e _ => collision_bare_bound (m := m) (g := g) p S e)).mono
  simp only [Finset.card_univ, Edge, Fintype.card_prod, Nat.cast_mul, recordCount]
  exact le_of_eq (by ring)

variable [DecidableEq σ] {κ D : ℝ} {J q : ℕ}

theorem chain_tail_bound (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J)
    (hN : 2 ≤ recordCount n σ) (hq : 1 ≤ q) :
    ‖chain (energy κ) D (potential p S : Op n m g) q‖ ≤
      208 * (recordCount n σ : ℝ)^3 * p.cutoff m *
        (errorRatio (recordCount n σ) m J q D)^q := by
  cases q with
  | zero => omega
  | succ j =>
    apply (terminal_bound _ _ _ _).trans
    have h := inverse_global_bound p S hκ hD hc hN
      (show j + 1 ≤ 2 * (j + 1) by omega)
    have hd := decay_nonneg (recordCount n σ) m J (j + 1) (zero_le_one.trans hD)
    have h' := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd
      (decay_le_ratio _ _ _ _ (zero_le_one.trans hD)) _) (by positivity))
    apply le_trans _ (le_of_eq (show 2 * (2 * (recordCount n σ : ℝ) *
        errorRatio (recordCount n σ) m J (j + 1) D^(j + 1)) *
        (52 * (recordCount n σ : ℝ)^2 * p.cutoff m) = _ by ring))
    exact mul_le_mul (mul_le_mul_of_nonneg_left h' (by norm_num))
      (potential_bare_bound p S).opNorm (norm_nonneg _) (mul_nonneg (by norm_num)
        ((norm_nonneg _).trans h'))

/-- Full first-crossing error plus the separate bare terminal chain. -/
theorem frame_remainder_bound (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J)
    (hN : 2 ≤ recordCount n σ) (hq : 1 ≤ q) (hr : errorRatio (recordCount n σ) m J q D ≤ 1) :
    ‖remainder (energy κ) D (potential p S : Op n m g) q‖ ≤
      truncationFactor (recordCount n σ) (p.cutoff m) D *
        (errorRatio (recordCount n σ) m J q D)^q := by
  have hd := decay_nonneg (recordCount n σ) m J q (zero_le_one.trans hD)
  have hh := (decay_le_ratio (recordCount n σ) m J q (zero_le_one.trans hD)).trans hr
  let B := 2 * (recordCount n σ : ℝ) * D^2 * (decay (recordCount n σ) m J q D)^(q + 1)
  have hb : 0 ≤ B := by unfold B; positivity
  rw [truncationFactor, add_mul]
  refine (remainder_bound _ _ _ _ (potential_adjoint _ _) hb ?_).trans
    (add_le_add (history_factor hD hr) (chain_tail_bound p S hκ hD hc hN hq))
  intro k hk hk' X hX
  apply (nested_global_bound p S hκ hD hc hJ hN hk' hX).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd hh hk) (by positivity)

theorem frame_propagator_bound (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J)
    (hN : 2 ≤ recordCount n σ) (hq : 1 ≤ q)
    (hr : errorRatio (recordCount n σ) m J q D ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    let W : Op n m g := potential p S
    let E : Config n m g → ℝ := energy κ
    let R := rotation E D W q 1
    ‖evolve (kinetic E + W) t - R * evolve (kinetic E + central E D W q) t * Rᴴ‖ ≤
      t * (truncationFactor (recordCount n σ) (p.cutoff m) D *
        (errorRatio (recordCount n σ) m J q D)^q) :=
  (rotation_bound _ _ (potential_adjoint p S) q ht).trans
    (mul_le_mul_of_nonneg_left (frame_remainder_bound p S hκ hD hc hJ hN hq hr) ht)

end CoulombDynamics.Frame
