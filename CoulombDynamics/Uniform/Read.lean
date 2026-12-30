module

public import CoulombDynamics.Uniform.Input

/-!
# Terminating accuracy queries and a fixed bound on every answer
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

variable {n m k b C : ℕ} {T ε : ℝ} {p : Parameters}

/-- A stop certificate checks only the prefix read so far. -/
def Stop (f : ℕ → ℤ) (b : ℕ) :=
  accepts (f b) = true ∧ ∀ k < b, accepts (f k) = false

theorem probe_passed (f : ℕ → ℤ) (i : ℕ) : ∀ k < probe f i, accepts (f k) = false := by
  induction i with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ i ih =>
    intro k hk
    rw [probe] at hk
    dsimp only at hk
    split at hk
    · exact ih k hk
    rename_i h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h'|h'
    · exact ih k h'
    rwa [h',Bool.eq_false_iff]

theorem Stop.unique {f : ℕ → ℤ} (h : Stop f b) (h' : Stop f k) : b = k := by
  rcases lt_trichotomy b k with hs|hs|hs
  · exact False.elim (Bool.false_ne_true ((h'.2 b hs).symm.trans h.1))
  · exact hs
  exact False.elim (Bool.false_ne_true ((h.2 k hs).symm.trans h'.1))

theorem terminating (s : ∀ k, DyadicSample k ε) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ht : 0 ≤ T) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ b, Stop (fun k => (s k).code) b ∧ b ≤ budgetLog n m T ε+3 := by
  obtain ⟨_,_,_,hb⟩ := scale_bounds hn hm ht he he'
  obtain ⟨hk,ha⟩ := probe_accepts s he hb
  exact ⟨_,⟨ha,probe_passed _ _⟩,hk⟩

theorem read_bound (s : ∀ k, DyadicSample k ε) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ht : 0 ≤ T) (he : 0 < ε) (he' : ε ≤ 1)
    (h : Stop (fun k => (s k).code) b) :
    b ≤ budgetLog n m T ε+3 ∧
    ∀ k ≤ b, (s k).code.natAbs ≤ 2^(budgetLog n m T ε+4) := by
  obtain ⟨j,hj,hj'⟩ := terminating s hn hm ht he he'
  have := h.unique hj
  exact ⟨by omega, fun k hk => (precision_code_bound s he he' k).trans
    (Nat.pow_le_pow_right (by decide) (by omega))⟩

def readIndex (n m : ℕ) (a : Supply p T) (s : ∀ k, DyadicSample k ε) (b : ℕ) :=
  calibration n m b (a.time 0).code (s b).code

theorem readIndex_spec (n m : ℕ) (ht : 0 ≤ T) (he : 0 < ε)
    (a : Supply p T) (s : ∀ k, DyadicSample k ε) (h : Stop (fun k => (s k).code) b) :
    budgetLog n m T ε ≤ readIndex n m a s b ∧ readIndex n m a s b ≤ budgetLog n m T ε+3 :=
  safe_scale _ _ ht he h.1

end CoulombDynamics.Uniform
