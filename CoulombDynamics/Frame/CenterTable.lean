module

public import CoulombDynamics.Frame.ChainTable

/-!
# The complete ordered expression on a fixed assignment

Nested conjugations are indexed by added degree. The weights at each
integration step are reciprocals of the new degree. The same table bounds
apply to all first-crossing expressions, before unitary conjugation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


variable {α ι τ β : Type*} [Fintype ι]
variable (K : (j : ℕ) → Table α ι (j + 1))

/-- Conjugation of a homogeneous table by the inverse-chain family. -/
def adTable : (d : ℕ) → {k : ℕ} → Table α ι k → Table α ι (d + k)
  | 0, k, F => degreeCast (Nat.zero_add k).symm F
  | d + 1, k, F => averageTable d fun j =>
      if hj : j ≤ d then
        degreeCast (show d - j + (j + 1 + k) = d + 1 + k by omega)
          (adTable (d - j) (joinTable (K j) F))
      else 0
termination_by d _ _ => d
decreasing_by omega

/-- Integrate the distinguished low-pass table after ordered conjugation. -/
def centerTable (Y : (j : ℕ) → Table α ι (j + 1)) (d : ℕ) : Table α ι (d + 1) :=
  averageTable d fun j =>
    if hj : j ≤ d then
      degreeCast (show d - j + (j + 1) = d + 1 by omega) (adTable K (d - j) (Y j))
    else 0

theorem nested_scale {a D : ℝ} (ha : 0 ≤ a) (j k : ℕ) :
    2 * a^(j + 1) * (D^2 * (2 * a)^k) ≤ D^2 * (2 * a)^(j + 1 + k) := by
  rw [pow_add _ (j + 1), mul_pow _ _ (j + 1)]
  have hp : (2 : ℝ) ≤ 2^(j + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : 1 ≤ j + 1)
  nlinarith [mul_le_mul_of_nonneg_right hp
    (show 0 ≤ a^(j + 1) * (D^2 * (2 * a)^k) by positivity)]

section Generic

variable [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ] [Fintype β]
variable {label : τ → α} {a D : ℝ}
variable {A : (j : ℕ) → Table α (τ → β) (j + 1)}
    {G : ℕ → Matrix (τ → β) (τ → β) ℂ}

theorem adTable_law (ha : 0 ≤ a)
    (hG : ∀ j, TableLaw label (A j) (G j) (a^(j + 1)) true)
    (d : ℕ) {k : ℕ} {F : Table α (τ → β) k} {X : Matrix (τ → β) (τ → β) ℂ}
    (hF : TableLaw label F X (D^2 * (2 * a)^k) false) :
    TableLaw label (adTable A d F) (conjugateCoeff G d X) (D^2 * (2 * a)^(d + k)) false := by
  induction d using Nat.strong_induction_on generalizing k F X with
  | ind d ih =>
    cases d with
    | zero =>
      rw [adTable, conjugateCoeff_zero]
      have h := hF.cast (Nat.zero_add k).symm
      simpa only [Nat.zero_add] using h
    | succ d =>
      rw [adTable, conjugateCoeff_succ]
      apply TableLaw.average
      intro j hj
      have h : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [dite_eq_left h]
      have he : d - j + (j + 1 + k) = d + 1 + k := by omega
      have hb := ((hG j).join hF).mono (nested_scale ha j k)
      have ht := (ih (d - j) (by omega) hb).cast he
      exact ht.mono (by rw [he])

theorem centerTable_law (ha : 0 ≤ a)
    (hG : ∀ j, TableLaw label (A j) (G j) (a^(j + 1)) true)
    {Y : (j : ℕ) → Table α (τ → β) (j + 1)} {H : ℕ → Matrix (τ → β) (τ → β) ℂ}
    (hY : ∀ j, TableLaw label (Y j) (H j) (D^2 * a^(j + 1)) false) (d : ℕ) :
    TableLaw label (centerTable A Y d) (integratedCoeff G H d)
      (D^2 * (2 * a)^(d + 1)) false := by
  rw [centerTable, integratedCoeff]
  apply TableLaw.average
  intro j hj
  have h : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [dite_eq_left h]
  have he : d - j + (j + 1) = d + 1 := by omega
  have hm : D^2 * a^(j + 1) ≤ D^2 * (2 * a)^(j + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (by linarith) _) (sq_nonneg _)
  have ht := (adTable_law ha hG (d - j) ((hY j).mono hm)).cast he
  exact ht.mono (by rw [he])

end Generic

open CoulombDynamics.Model

variable {n m g : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
variable (p : Parameters) (S : Charges σ) {κ D : ℝ} {J : ℕ}

theorem central_table (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J) (j : ℕ) :
    TableLaw (site σ)
      (centerTable (inverseTable p S κ D) (lowTable p S κ D) j :
        CollisionTable n m g σ (j + 1))
      (integratedCoeff (inverseCoeff (energy κ) D (potential p S))
        (lowCoeff (energy κ) D (potential p S)) j)
      (D^2 * (2 * chainRatio m D J)^(j + 1)) false :=
  centerTable_law (chainRatio_nonneg _ (zero_le_one.trans hD) _)
    (inverseTable_law p S hκ hD hc) (lowTable_law p S hκ hD hc hJ) _

/-- A first crossing is an individual nested commutator, so it obeys the
same estimate as the terms averaged into the central table. -/
theorem nested_table (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J)
    {k : ℕ} {X : Op n m g} (hX : Nested (energy κ) D (potential p S) k X) :
    ∃ F : CollisionTable n m g σ k,
      TableLaw (site σ) F X (D^2 * (2 * chainRatio m D J)^k) false := by
  have ha := chainRatio_nonneg m (zero_le_one.trans hD) J
  induction hX with
  | start j =>
    refine ⟨_, (lowTable_law p S hκ hD hc hJ j).mono ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (by linarith) _) (_root_.sq_nonneg _)
  | @step k X hx j ih =>
    obtain ⟨F, hF⟩ := ih
    have he : j + 1 + k = k + j + 1 := by omega
    have ht := (((inverseTable_law p S hκ hD hc j).join hF).mono
      (nested_scale ha j k)).cast he
    exact ⟨_, ht.mono (by rw [he])⟩

end CoulombDynamics.Frame
