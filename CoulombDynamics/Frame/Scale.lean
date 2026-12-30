module

public import CoulombDynamics.Frame.CenterTable
public import CoulombDynamics.Frame.Grouping
public import CoulombDynamics.Frame.Propagation

/-!
# Constants for a finite frame truncation

The padded support bound uses 2q+1 endpoints per label field, so it
continues to hold through the first crossing. The outer factor q+1
pays for the number of stopping histories in the remainder recurrence.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

def recordCount (n : ℕ) (σ : Type*) [Fintype σ] := Fintype.card (Label n σ)

theorem recordCount_eq (n : ℕ) (σ : Type*) [Fintype σ] :
    recordCount n σ = n + Fintype.card σ := by simp [recordCount, Label]

def labelWidth (q : ℕ) : ℝ := 2 * q + 1

def degreeBase (m J q : ℕ) : ℝ := (labelWidth q)^2 * (8 * J * bareScale m)

def errorBase (m J q : ℕ) : ℝ := ((q : ℝ) + 1) * degreeBase m J q

def decay (N m J q : ℕ) (D : ℝ) := N * (degreeBase m J q / D)

def errorRatio (N m J q : ℕ) (D : ℝ) := N * (errorBase m J q / D)

theorem degreeBase_pos (m : ℕ) {J : ℕ} (hJ : 1 ≤ J) (q : ℕ) : 0 < degreeBase m J q := by
  unfold degreeBase labelWidth
  have h := bareScale_pos m
  positivity

theorem errorBase_pos (m : ℕ) {J : ℕ} (hJ : 1 ≤ J) (q : ℕ) : 0 < errorBase m J q := by
  unfold errorBase
  have h := degreeBase_pos m hJ q
  positivity

theorem errorBase_ge (m J q : ℕ) : degreeBase m J q ≤ errorBase m J q := by
  have h := bareScale_pos m
  exact le_mul_of_one_le_left (by unfold degreeBase; positivity) (by simp)

theorem decay_nonneg (N m J q : ℕ) {D : ℝ} (hD : 0 ≤ D) : 0 ≤ decay N m J q D := by
  have h := bareScale_pos m
  unfold decay degreeBase
  positivity

theorem decay_mul (N m J q : ℕ) (D : ℝ) :
    ((q : ℝ) + 1) * decay N m J q D = errorRatio N m J q D := by
  unfold decay errorRatio errorBase
  ring

theorem decay_le_ratio (N m J q : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    decay N m J q D ≤ errorRatio N m J q D := by
  rw [← decay_mul]
  exact le_mul_of_one_le_left (decay_nonneg N m J q hD) (by simp)

theorem labelWidth_ge {k q : ℕ} (hk : k ≤ 2 * q) : (k : ℝ) + 1 ≤ labelWidth q := by
  unfold labelWidth
  exact_mod_cast (show k + 1 ≤ 2 * q + 1 by omega)

theorem degreeBase_eq (m J q : ℕ) (D : ℝ) :
    labelWidth q ^ 2 * (2 * chainRatio m D J) = degreeBase m J q / D := by
  unfold degreeBase chainRatio pathRatio
  ring

theorem homogeneous_bound_eq (N m J q k : ℕ) (D b : ℝ) :
    2 * (N : ℝ)^(k + 1) * (((labelWidth q)^2)^k * (b * (2 * chainRatio m D J)^k)) =
      2 * N * b * (decay N m J q D)^k := by
  rw [decay, ← degreeBase_eq, mul_pow, mul_pow, pow_succ _ k]
  ring

variable {n m g : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
variable (p : Parameters) (S : Charges σ) {κ D : ℝ} {J q : ℕ}

theorem inverse_table_relaxed (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (j : ℕ) :
    TableLaw (site σ) (inverseTable p S κ D j : CollisionTable n m g σ (j + 1))
      (inverseCoeff (energy κ) D (potential p S) j) ((2 * chainRatio m D J)^(j + 1)) true := by
  have h := chainRatio_nonneg m (zero_le_one.trans hD) J
  exact (inverseTable_law p S hκ hD hc j).mono (pow_le_pow_left₀ h (by linarith) _)

theorem inverse_global_bound (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hN : 2 ≤ recordCount n σ)
    {j : ℕ} (hj : j + 1 ≤ 2 * q) :
    ‖inverseCoeff (energy κ) D (potential p S : Op n m g) j‖ ≤
      2 * recordCount n σ * (decay (recordCount n σ) m J q D)^(j + 1) := by
  have h := chainRatio_nonneg m (zero_le_one.trans hD) J
  apply ((inverse_table_relaxed p S hκ hD hc j).norm_bound
    (by positivity) hN (labelWidth_ge hj)).trans_eq
  simpa only [one_mul, mul_one, recordCount] using
    homogeneous_bound_eq (recordCount n σ) m J q (j + 1) D 1

theorem nested_global_bound (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J) (hN : 2 ≤ recordCount n σ)
    {k : ℕ} (hk : k ≤ 2 * q) {X : Op n m g}
    (hX : Nested (energy κ) D (potential p S) k X) :
    ‖X‖ ≤ 2 * recordCount n σ * D^2 * (decay (recordCount n σ) m J q D)^k := by
  obtain ⟨F,hF⟩ := nested_table p S hκ hD hc hJ hX
  have h := chainRatio_nonneg m (zero_le_one.trans hD) J
  apply (hF.norm_bound (by positivity) hN (labelWidth_ge hk)).trans_eq
  exact homogeneous_bound_eq _ _ _ _ _ _ _

theorem inverse_support_bound (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) {j : ℕ} (hj : j + 1 ≤ 2 * q)
    (s : Finset (Label n σ)) :
    EntryBound (onSupport (inverseTable p S κ D j) s : Op n m g)
      ((degreeBase m J q / D)^(j + 1)) := by
  have h := chainRatio_nonneg m (zero_le_one.trans hD) J
  apply ((inverse_table_relaxed p S hκ hD hc j).support_bound_padded
    (by positivity) (labelWidth_ge hj) s).mono
  rw [← mul_pow, degreeBase_eq]

theorem central_support_bound (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J)
    {j : ℕ} (hj : j + 1 ≤ 2 * q) (s : Finset (Label n σ)) :
    EntryBound (onSupport (centerTable (inverseTable p S κ D) (lowTable p S κ D) j) s : Op n m g)
      (D^2 * (degreeBase m J q / D)^(j + 1)) := by
  have h := chainRatio_nonneg m (zero_le_one.trans hD) J
  apply ((central_table p S hκ hD hc hJ j).support_bound_padded
    (by positivity) (labelWidth_ge hj) s).mono
  rw [mul_left_comm, ← mul_pow, degreeBase_eq]

end CoulombDynamics.Frame
