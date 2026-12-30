module

public import CoulombDynamics.Returns.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Finite population correction in the second moment -/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Matrix Fermion
open scoped Matrix.Norms.L2Operator

theorem finite_population (n k d c : ℝ) (hn : 1 < n) :
    k * d + k * (k - 1) * c =
      k * (k - 1) / (n * (n - 1)) * (n * d + n * (n - 1) * c) +
      k * (n - k) / (n * (n - 1)) * (n * d) := by
  have hn' : 0 < n := by linarith
  have hd : 0 < n-1 := by linarith
  field_simp
  ring

theorem population_bounds {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    (k : ℝ) * (k - 1) / (n * ((n:ℝ) - 1)) ≤ ((k : ℝ) / n)^2 ∧
    (k : ℝ) * (n - (k : ℝ)) / (n * ((n:ℝ) - 1)) * n ≤ k := by
  have h₁ : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn' : 0 < (n:ℝ) := by linarith
  have hd : 0 < (n:ℝ) - 1 := by linarith
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg k)]
  · by_cases h : k = 0
    · simp [h]
    have hkp : 0 < (k : ℝ) := by positivity
    have hko : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    field_simp
    linarith

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem sample_square {ψ : (Fin n → ι) → ℂ} (h : Alternating ψ) (X : Matrix ι ι ℂ)
    (hn : 2 ≤ n) (s : Finset (Fin n)) :
    mass (sample s X ψ) =
      (s.card : ℝ) * (s.card - 1 : ℝ) / (n * ((n:ℝ) - 1)) * mass (liftOne X ψ) +
      (s.card : ℝ) * (n - (s.card:ℝ)) / (n * ((n:ℝ) - 1)) *
        ∑ i, mass (slot i X ψ) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have he (i : Fin n) : mass (slot i X ψ) = mass (slot a X ψ) := by
    unfold mass
    rw [covariance_swap h X i i i a, Equiv.swap_apply_left]
  rw [sampled_square h X s hab, show liftOne X ψ = sample Finset.univ X ψ from rfl,
    sampled_square h X _ hab, Finset.card_univ, Fintype.card_fin,
    Finset.sum_congr rfl (fun i _ => he i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact finite_population _ _ _ _ (by exact_mod_cast (show 1 < n by omega))

theorem sample_square_le [DecidableEq ι] {ψ : (Fin n → ι) → ℂ} (h : Alternating ψ)
    (hu : mass ψ = 1) {X : Matrix ι ι ℂ} (hX : ‖X‖ ≤ 1) (hn : 2 ≤ n)
    (s : Finset (Fin n)) :
    mass (sample s X ψ) ≤ ((s.card : ℝ) / n)^2 * mass (liftOne X ψ) + s.card := by
  have hk : s.card ≤ n := by simpa using s.card_le_univ
  obtain ⟨h₁,h₂⟩ := population_bounds hn hk
  have hdiag : (∑ i, mass (slot i X ψ)) ≤ n := by
    calc
      _ ≤ ∑ _ : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => (slot_mass i hX ψ).trans hu.le
      _ = _ := by simp
  have hk' : (s.card:ℝ) ≤ n := by exact_mod_cast hk
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [sample_square h X hn s]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (pair_self_nonneg _))
    ((mul_le_mul_of_nonneg_left hdiag (div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hk'))
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hn')))).trans h₂)

end CoulombDynamics.Returns
