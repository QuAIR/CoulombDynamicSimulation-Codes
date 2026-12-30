module

public import CoulombDynamics.Uniform.Stream.ClockStep
public import CoulombDynamics.Uniform.Words

/-!
# Multiplication of the two rounded time numerators

The coefficient is read as a signed dyadic sample. A negative sample
is clamped before unsigned subtraction. Both magnitudes are produced
in one simultaneous update and receive opposite signs in the renderer.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Clock

open Model CoulombDynamics.Frame Machine

variable {L a k : ℕ} {t h : ℝ} {v : Reg → ℕ} {P : Parameters}

theorem Outputs.bounded (hv : Outputs (L+7) a k t h v) (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hu : t+h ≤ (2:ℝ)^L) (f : DyadicSample (L+7) (physicalPrefactor P)) :
    ∀ i, multipliers v f.code i ≤ 2^productBits (L+7) := by
  have ht' := sample_code_bound (⟨_,hv.left⟩ : DyadicSample (L+7) t)
    (by rw [abs_of_nonneg ht]; exact (le_add_of_nonneg_right hh).trans hu : |t| ≤ (2:ℝ)^L)
  have hu' := sample_code_bound (⟨_,hv.right⟩ : DyadicSample (L+7) (-(t+h)))
    (by rw [abs_neg,abs_of_nonneg (add_nonneg ht hh)]; exact hu : |-(t+h)| ≤ (2:ℝ)^L)
  have hf := sample_code_bound f
    (by rw [abs_of_nonneg (prefactor_nonnegative P)]; norm_num; exact prefactor_le P :
      |physicalPrefactor P| ≤ (2:ℝ)^5)
  have hw : 2^(L+1+(L+7)) ≤ 2^productBits (L+7) :=
    Nat.pow_le_pow_right (by decide) (by unfold productBits; omega)
  intro i
  cases i with
  | prev =>
    have hw' : 2^(5+1+(L+7)) ≤ 2^productBits (L+7) :=
      Nat.pow_le_pow_right (by decide) (by unfold productBits; omega)
    change f.code.toNat ≤ _
    omega
  | gap => simpa only [multipliers,Int.natAbs_natCast] using ht'.trans hw
  | half => simpa only [multipliers,Int.natAbs_neg,Int.natAbs_natCast] using hu'.trans hw

theorem Outputs.products (hv : Outputs (L+7) a k t h v) (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hu : t+h ≤ (2:ℝ)^L) (f : DyadicSample (L+7) (physicalPrefactor P)) :
    let u := magnitudes (L+7) v f.code
    (-(u .gap : ℤ)) = -(v .gap : ℤ) * max 0 (f.code-1) ∧
    (u .half : ℤ) = -(-(v .half:ℤ)) * max 0 (f.code-1) := by
  have he : ((f.code.toNat - 1 : ℕ) : ℤ) = max 0 (f.code-1) := by omega
  dsimp only [magnitudes]
  rw [tick_eq _ (hv.bounded ht hh hu f)]
  change -((v .gap * (f.code.toNat - 1) : ℕ) : ℤ) = _ ∧
    ((v .half * (f.code.toNat - 1) : ℕ) : ℤ) = _
  simp only [Nat.cast_mul,he,neg_mul,neg_neg,and_self]

end CoulombDynamics.Uniform.Clock
