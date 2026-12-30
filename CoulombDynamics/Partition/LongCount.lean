module

public import CoulombDynamics.Partition.LongClock
public import CoulombDynamics.Execution.Polynomial

/-!
# Resource bounds for the complete time interval

The gate and depth multipliers grow linearly with the number of steps.
The physical registers are the same for every step. For any fixed
polynomial leaf cost and polynomial word bound, only a constant lower
cutoff on the extrapolation order is needed in addition to a logarithmic
size bound.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.LongClock

open Execution ColorWord Real

variable {N Q S w H m g : ℕ} {T : ℝ}

/-- The per-slot wire count includes the input header and both payload slots. -/
def wireRate (u : Overhead) := 64 * (Overhead.input+1) + u

theorem wires (u : Overhead) (S : ℕ) (hw : w ≤ H) (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Fintype.card (Registers u H S w m g) ≤ S * wireRate u H := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  change S * _ + S * _ ≤ S * (64*(H+1)+u H)
  rw [Nat.mul_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Transit.row_le hw hm hg)) _

def perStep (u : Overhead) (N Q H : ℕ) :=
  (u H : ℝ) * (N:ℝ)^2 * exp (-(Q:ℝ)/4)

def totalError (u : Overhead) (N Q H : ℕ) (T : ℝ) :=
  (count Q T : ℝ) * perStep u N Q H

theorem perStep_nonneg (u : Overhead) (N Q H : ℕ) :
    0 ≤ perStep u N Q H := by unfold perStep; positivity

theorem sizes (hN : 1 ≤ N) (hT : 0 ≤ T)
    (hlog : log (2*(N:ℝ)+T) ≤ (Q:ℝ)/64) :
    2*N ≤ 2^Q ∧ (N:ℝ) ≤ exp ((Q:ℝ)/64) ∧ 1+T ≤ exp ((Q:ℝ)/64) := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hc := (log_le_iff_le_exp (by positivity : 0 < 2*(N:ℝ)+T)).mp hlog
  refine ⟨?_,by linarith,by linarith⟩
  have h : 2*(N:ℝ) ≤ (2:ℝ)^Q := calc
    _ ≤ exp ((Q:ℝ)/64) := by linarith
    _ ≤ exp ((Q:ℝ)/2) := exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) Q])
    _ ≤ (7/4:ℝ)^Q := exp_half_le Q
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) Q
  exact_mod_cast h

/-- A single threshold works for all records, durations and clocks.
The leaf cost and word-size polynomials are fixed before choosing it. -/
theorem exponential (u height : Overhead) :
    ∃ q₀ : ℕ, ∀ {N Q H : ℕ} {T : ℝ}, q₀ ≤ Q → H ≤ height Q →
      1 ≤ N → 0 ≤ T → log (2*(N:ℝ)+T) ≤ (Q:ℝ)/64 →
      totalError u N Q H T ≤ exp (-(Q:ℝ)/8) := by
  obtain ⟨q₀,h₀⟩ := ((rate+1)*(u.subst height)).absorbed 16 (by decide)
  refine ⟨q₀,?_⟩
  intro N Q H T hQ hH hN hT hlog
  have hp : ((rate Q : ℝ)+1)*u H ≤ exp ((Q:ℝ)/16) := by
    refine le_trans (b:=(((rate+1)*(u.subst height) : Overhead) Q : ℝ)) ?_ ?_
    · rw [Overhead.times_eval,Overhead.plus_eval,Overhead.subst_apply,
        Overhead.numeral_eval,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (u.monotone hH)) (by positivity)
    exact_mod_cast h₀ Q hQ
  obtain ⟨_,hn,ht⟩ := sizes hN hT hlog
  calc
    _ ≤ (((rate Q : ℝ)+1)*(1+T)) * perStep u N Q H :=
      mul_le_mul_of_nonneg_right (count_le hT Q) (perStep_nonneg ..)
    _ = ((rate Q : ℝ)+1)*u H * (1+T) * ((N:ℝ)*N) * exp (-(Q:ℝ)/4) := by
      unfold perStep
      ring
    _ ≤ exp ((Q:ℝ)/16) * exp ((Q:ℝ)/64) * (exp ((Q:ℝ)/64)*exp ((Q:ℝ)/64)) *
        exp (-(Q:ℝ)/4) := by gcongr
    _ ≤ _ := by
      simp only [← exp_add,exp_le_exp]
      linarith [Nat.cast_nonneg (α:=ℝ) Q]

end CoulombDynamics.Partition.Window.LongClock
