module

public import CoulombDynamics.Uniform.Duration
public import CoulombDynamics.Execution.Polynomial

/-!
# One shared power of four for truncation and recursive simulation

The constants are fixed before the instance. Rounding up to a power of
four produces at most a factor of four in the linear precision scale.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Overhead

def demand (C a : ℕ) : Overhead :=
  256 * (const a + 128 + (2 + 3*const C + input) + input)

def resolution (C a L : ℕ) := 4 ^ Nat.clog 4 (demand C a L)

def allowance (C a : ℕ) : Overhead := 4 * demand C a

theorem demand_eq (C a L : ℕ) : demand C a L = 256*(a+128+sizeBits C L+L) := by
  rfl

theorem resolution_interval (C a L : ℕ) :
    demand C a L ≤ resolution C a L ∧ resolution C a L ≤ allowance C a L := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  have h : 1 < demand C a L := by rw [demand_eq]; omega
  have hk := Nat.clog_pos (by decide : 1 < 4) h
  rw [resolution,← Nat.succ_pred_eq_of_pos hk,pow_succ',allowance,times_eval,numeral_eval]
  exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 4 h).le

theorem resolution_linear (C a : ℕ) :
    ∃ k : ℕ, ∀ L : ℕ, resolution C a L ≤ k * (1+L) := by
  refine ⟨4*256*(a+128+(2+3*C)+2),fun L => (resolution_interval C a L).2.trans ?_⟩
  rw [allowance,times_eval,numeral_eval,demand_eq,sizeBits]
  nlinarith

structure Tuned (C a L Q : ℕ) : Prop where
  power : ∃ k : ℕ, Q = 4^k
  low : 256*(a+128+sizeBits C L+L) ≤ Q
  high : Q ≤ allowance C a L

theorem resolution_tuned (C a L : ℕ) : Tuned C a L (resolution C a L) :=
  ⟨⟨_,rfl⟩,by rw [← demand_eq]; exact (resolution_interval C a L).1,
    (resolution_interval C a L).2⟩

namespace Tuned

variable {C a L Q : ℕ} (h : Tuned C a L Q)
include h

theorem ge : 128 ≤ Q := by have := h.low; omega
theorem positive : 0 < Q := lt_of_lt_of_le (by decide) h.ge
theorem index : L ≤ Q := by have := h.low; omega
theorem start : a ≤ Q := by have := h.low; omega
theorem order : frameOrder C L ≤ Q := by
  have := h.low; unfold sizeBits at this; unfold frameOrder; omega
theorem bits : roundingBits C L ≤ Q := by
  have := h.low; unfold sizeBits at this; unfold roundingBits; omega
theorem labels : sizeBits C L + 3 ≤ Q := by have := h.low; omega

theorem records {N : ℕ} (hN : N ≤ 2^(sizeBits C L)) : 2*N ≤ 2^Q := by
  have hh := h.labels
  apply (Nat.mul_le_mul_left _ hN).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Tuned

end CoulombDynamics.FinalTime
