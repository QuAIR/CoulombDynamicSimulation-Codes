module

public import CoulombDynamics.Returns.ExampleClocks

/-!
# Speed and effective count in the sixth-power example
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Example

open Execution Model

variable {s g C n₀ : ℕ} {P : Parameters} {ε : ℝ}

def constant (C : ℕ) : ℝ := 244 + 52*C

theorem speed_bound (g : ℕ) (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) :
    speed P (s^6) (s^11) g ≤ constant C * (s:ℝ)^24 := by
  have h₁ := ha.2
  rw [Nat.cast_pow] at h₁
  have h₂ : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  have hpow : (s:ℝ)^21 ≤ (s:ℝ)^24 := pow_le_pow_right₀ (scale_pos hs).le (by decide)
  apply (add_le_add (norm_H P) (norm_A P)).trans
  rw [cutoff hs hp,Nat.cast_pow]
  calc
    _ ≤ (6*16*(s:ℝ)^6*((s:ℝ)^9)^2 +
          52*(s:ℝ)^6*((s:ℝ)^6+C*(s:ℝ)^6)*(s:ℝ)^9) +
          6*16*(s:ℝ)^6*((s:ℝ)^9)^2 := by gcongr
    _ = 192*(s:ℝ)^24 + 52*(1+(C:ℝ))*(s:ℝ)^21 := by ring
    _ ≤ 192*(s:ℝ)^24 + 52*(1+(C:ℝ))*(s:ℝ)^24 := by gcongr
    _ = _ := by unfold constant; ring

theorem span_error (g : ℕ) (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) :
    count s * smallGap s * speed P (s^6) (s^11) g ≤ constant C/(s:ℝ)^6 := by
  rw [short_span hs]
  refine (mul_le_mul_of_nonneg_left (speed_bound g hs hp ha) (by unfold span; positivity)).trans_eq ?_
  unfold span
  field_simp

def threshold (n₀ C : ℕ) (ε : ℝ) := max 2 (max n₀ ⌈2*constant C/ε⌉₊)

theorem large_enough (he : 0 < ε) (hs : threshold n₀ C ε ≤ s) :
    2 ≤ s ∧ n₀ ≤ s^6 ∧ constant C/(s:ℝ)^6 ≤ ε/2 := by
  obtain ⟨hs,h'⟩ := max_le_iff.mp hs
  obtain ⟨hn,hc⟩ := max_le_iff.mp h'
  have hp : s ≤ s^6 := Nat.le_self_pow (by decide) s
  refine ⟨hs,hn.trans hp,?_⟩
  have h := (div_le_iff₀ he).mp (Nat.ceil_le.mp (hc.trans hp))
  rw [div_le_iff₀ (by positivity)]
  rw [Nat.cast_pow] at h
  linarith

theorem effective_uniform_example (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2) :
    effective (detection (s^6) (P.cutoff (s^11))) (uniform s) = (s:ℝ)^15 := by
  rw [detect hs hp, uniform,
    effective_uniform _ (gap_order hs).1 (gap_order hs).2.1, Nat.cast_pow]

theorem effective_blocks (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2) :
    let d := detection (s^6) (P.cutoff (s^11))
    (s:ℝ)^12 ≤ effective d (blocks s) ∧
      effective d (blocks s) ≤ (s:ℝ)^12 * (1 + 1/(s:ℝ)^14) := by
  dsimp only
  rw [detect hs hp, blocks, effective_repeatBlock, Nat.cast_pow]
  obtain ⟨hl,hu⟩ := effective_cluster (count s) (gap_order hs).1 (small_pos hs).le (main_gap hs)
  rw [short_span hs, span] at hu
  have he : 1/(s:ℝ)^30 / (1/(s:ℝ)^16) = 1/(s:ℝ)^14 := by field_simp
  rw [he] at hu
  exact ⟨le_mul_of_one_le_right (by positivity) hl,
    mul_le_mul_of_nonneg_left hu (by positivity)⟩

end CoulombDynamics.Returns.Example
