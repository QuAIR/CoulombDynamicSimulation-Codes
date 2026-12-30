module

public import Mathlib

/-!
# Counting connected collision supports

Source records are included when forming supports. The intersection test here is
only a necessary condition for a commutator to survive, so counting a common
source as an intersection is harmless.
-/

@[expose] public section

set_option autoImplicit false

namespace CoulombDynamics.Frame

/-- Bracket syntax before expanding commutator signs. -/
inductive Word (α : Type*) where
  | edge (a b : α)
  | join (left right : Word α)

namespace Word

variable {α : Type*} [DecidableEq α]

/-- Number of occurrences of the interaction. -/
def degree : Word α → ℕ
  | .edge _ _ => 1
  | .join x y => x.degree + y.degree

/-- All labels touched by the syntax, including immutable sources. -/
def labels : Word α → Finset α
  | .edge a b => {a, b}
  | .join x y => x.labels ∪ y.labels

/-- A necessary condition for a nonzero nested commutator. -/
def Connected : Word α → Prop
  | .edge a b => a ≠ b
  | .join x y => x.Connected ∧ y.Connected ∧ (x.labels ∩ y.labels).Nonempty

theorem support_card {w : Word α} (h : w.Connected) :
    2 ≤ w.labels.card ∧ w.labels.card ≤ w.degree + 1 := by
  induction w with
  | edge a b =>
    change a ≠ b at h
    simp [labels, degree, h]
  | join x y hx hy =>
    obtain ⟨h₁, h₂, h₃⟩ := h
    obtain ⟨hxlo, hxhi⟩ := hx h₁
    obtain ⟨_, hyhi⟩ := hy h₂
    have hi := Finset.card_pos.mpr h₃
    have hc := Finset.card_union_add_card_inter x.labels y.labels
    constructor
    · exact hxlo.trans (Finset.card_le_card Finset.subset_union_left)
    · simp only [degree, labels]
      omega

end Word

/-- The number of subsets of size at most `k+1`, including redundant sizes
zero and one for convenience. -/
theorem support_count {N : ℕ} (hN : 2 ≤ N) (d : ℕ) :
    ∑ v ∈ Finset.range (d + 1), N.choose v ≤ 2 * N ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := Nat.choose_le_pow N (d + 1)
    rw [pow_succ] at h
    have h' := Nat.mul_le_mul_left (N ^ d) hN
    nlinarith

/-- Counting a padded endpoint list of a fixed length. -/
theorem endpoint_count {α : Type*} [Fintype α] (k : ℕ) :
    Fintype.card (Fin k → α × α) = (Fintype.card α ^ 2) ^ k := by
  simp [pow_two]

/-- The shifted geometric tail bound used both for one support and for
the first degree above the truncation threshold. -/
theorem geometric_tail {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (start len : ℕ) :
    ∑ i ∈ Finset.range len, r ^ (start + i) ≤ 2 * r ^ start := by
  induction len generalizing start with
  | zero => simp; positivity
  | succ len ih =>
    rw [Finset.sum_range_succ', Nat.add_zero]
    rw [Finset.sum_congr (s₂ := Finset.range len) (g := fun i => r ^ (start + 1 + i)) rfl
      (fun i _ => by congr 1; omega)]
    have hs := ih (start + 1)
    rw [pow_succ] at hs
    have hp : 0 ≤ r ^ start := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hr' hp]

/-- Envelope for a fixed support after choosing `D`.
We write its cardinality as `v + 2` to avoid negative exponents. -/
theorem fixed_support_envelope {N D D₀ ξ : ℝ}
    (hN : 0 < N) (hD : 0 < D) (hD₀ : 0 ≤ D₀)
    (_hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hscale : 64 * N * D₀ ≤ D * ξ)
    (hr : D₀ / D ≤ 1 / 2) (v len : ℕ) :
    ∑ i ∈ Finset.range len, (D₀ / D) ^ (v + 1 + i) ≤
      (2 * N)⁻¹ ^ (v + 1) * ξ ^ v := by
  have h : D₀ / D ≤ (2 * N)⁻¹ * ξ := by
    rw [div_le_iff₀ hD, mul_assoc, le_inv_mul_iff₀ (by positivity : 0 < 2 * N)]
    nlinarith [mul_nonneg hN.le hD₀]
  have h' : 2 * (D₀ / D) ≤ (2 * N)⁻¹ := by
    rw [← mul_div_assoc, div_le_iff₀ hD, le_inv_mul_iff₀ (by positivity : 0 < 2 * N)]
    nlinarith [mul_nonneg hN.le hD₀]
  calc
    _ ≤ 2 * (D₀ / D) ^ (v + 1) := geometric_tail (by positivity) hr _ _
    _ = 2 * (D₀ / D) * (D₀ / D) ^ v := by rw [pow_succ]; ring
    _ ≤ (2 * N)⁻¹ * ((2 * N)⁻¹ * ξ) ^ v :=
      mul_le_mul h' (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, pow_succ]; ring

/-- Global normalization from the number of supports. The geometric
factor `ρ` includes one factor of the number of records. -/
theorem global_coefficient_bound {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (∑ v ∈ Finset.range (k + 2), (N.choose v : ℝ)) * r ^ k ≤
      2 * N * (N * r) ^ k := by
  have h : (∑ v ∈ Finset.range (k + 2), (N.choose v : ℝ)) ≤ 2 * (N : ℝ) ^ (k + 1) := by
    exact_mod_cast support_count hN (k + 1)
  apply (mul_le_mul_of_nonneg_right h (pow_nonneg hr k)).trans_eq
  rw [mul_pow, pow_succ]
  ring

end CoulombDynamics.Frame
