module

public import CoulombDynamics.Frame.Sample
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# A rational approximation to the circular constant

Use π/4 = arctan(1/2) + arctan(1/3). The paired sums require
only a linear number of rational terms in the desired precision.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

def partialArc (m k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range k, (-1:ℚ)^i * ((m:ℚ)⁻¹ ^ (2*i+1) / ((2*i+1 : ℕ) : ℚ))

def partialPi (b : ℕ) : ℚ := 4 * (partialArc 2 (b+4) + partialArc 3 (b+4))

theorem arc_error {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    |Real.arctan (m:ℝ)⁻¹ - (partialArc m k : ℝ)| ≤ (1 / (2:ℝ))^k := by
  let x := (m:ℝ)⁻¹
  have hx : 0 < x := by unfold x; positivity
  have hu : x ≤ 1 / 2 := by
    unfold x
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have hu' : x < 1 := by linarith
  let f (i : ℕ) : ℝ := x^(2*i+1) / ((2*i+1:ℕ):ℝ)
  have ht (i : ℕ) : f i ≤ (1 / 2)^i := by
    calc
      _ ≤ x^(2*i+1) := div_le_self (by positivity) (by exact_mod_cast Nat.le_add_left 1 (2*i))
      _ ≤ x^i := pow_le_pow_of_le_one hx.le hu'.le (by omega)
      _ ≤ (1 / 2)^i := pow_le_pow_left₀ hx.le hu _
  have ha : Antitone f := by
    intro i j hij
    apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx.le hu'.le (by omega))
      (by positivity) (by gcongr)
  have hs : Summable f := Summable.of_nonneg_of_le (fun i => by unfold f; positivity)
    ht (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have harc : HasSum (fun i : ℕ => (-1:ℝ)^i * f i) (Real.arctan x) := by
    simpa only [f,mul_div_assoc] using (Real.hasSum_arctan (x:=x) (by
      rw [Real.norm_eq_abs, abs_of_pos hx]; exact hu'))
  have h := (alternating_series_error_bound f ha hs k).trans (ht k)
  rw [harc.tsum_eq] at h
  simpa only [partialArc,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_inv,
    Rat.cast_neg,Rat.cast_one,Rat.cast_natCast,f,x] using h

theorem pi_error (b : ℕ) :
    |Real.pi - (partialPi b : ℝ)| ≤ unitError b / 2 := by
  have h₂ := abs_le.mp (arc_error (m := 2) le_rfl (b+4))
  have h₃ := abs_le.mp (arc_error (m := 3) (by decide) (b+4))
  have he : (1 / 2 : ℝ)^(b+4) = unitError b / 16 := by
    rw [pow_add,div_pow,one_pow,unitError]; ring
  rw [he] at h₂ h₃
  norm_num only [Nat.cast_ofNat,partialPi,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat] at h₂ h₃ ⊢
  rw [abs_le]
  constructor <;> linarith [Real.arctan_inv_2_add_arctan_inv_3]

end CoulombDynamics.Uniform
