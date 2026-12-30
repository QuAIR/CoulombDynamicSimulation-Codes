module

public import CoulombDynamics.Partition.Wall

/-!
# Exact preparation of an arbitrary finite classical distribution

The final wire count and gate count are both one less than the support
array length, even in the presence of entries of zero weight.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Wall

open Finset Matrix Execution

def ratio (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Probability where
  val := x / (x + y)
  property := by
    refine ⟨by positivity, ?_⟩
    rcases (add_nonneg hx hy).eq_or_lt with he | he
    · rw [← he, div_zero]
      norm_num
    · rw [div_le_iff₀ he]
      linarith

theorem ratio_mass (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) * (ratio x y hx hy).val = x := by
  rcases (add_nonneg hx hy).eq_or_lt with he | he
  · rw [← he, zero_mul]
    linarith
  · exact mul_div_cancel₀ _ he.ne'

theorem ratio_first (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt (x + y) : ℂ) * (ratio x y hx hy).first = Real.sqrt x := by
  rw [Probability.first, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), ratio_mass]

theorem ratio_second (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt (x + y) : ℂ) * (ratio x y hx hy).second = Real.sqrt y := by
  rw [Probability.second, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
    mul_sub, mul_one, ratio_mass, add_sub_cancel_left]

variable {n : ℕ} (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k)

def tail (n : ℕ) (d : ℕ → ℝ) (m : ℕ) := ∑ k ∈ Ico m (n + 1), d k

theorem tail_nonneg (hd : ∀ k, 0 ≤ d k) (n m : ℕ) : 0 ≤ tail n d m :=
  sum_nonneg fun k _ => hd k

theorem tail_step (m : Fin n) : tail n d m.val = d m.val + tail n d (m.val + 1) :=
  sum_eq_sum_Ico_succ_bot (by omega : m.val < n + 1) d

theorem tail_end (n : ℕ) : tail n d n = d n := by simp [tail, Nat.Ico_succ_singleton]

def coin (m : Fin n) :=
  ratio (d m.val) (tail n d (m.val + 1)) (hd _) (tail_nonneg d hd _ _)

def upto (n : ℕ) : (m : ℕ) → m ≤ n → Code (Fin n)
  | 0, _ => []
  | m + 1, hm =>
    let i : Fin n := ⟨m, hm⟩
    upto n m (by omega) ++ [step i (coin d hd i)]

def ladder (n : ℕ) := upto d hd n n le_rfl

def prefixState (n m : ℕ) : Bits (Fin n) → ℂ :=
  (∑ k ∈ range m, (Real.sqrt (d k) : ℂ) • ket (word n k)) +
    (Real.sqrt (tail n d m) : ℂ) • ket (word n m)

theorem step_state (m : Fin n) :
    (step m (coin d hd m)).gate.eval *ᵥ prefixState d n m.val =
      prefixState d n (m.val + 1) := by
  unfold prefixState
  rw [mulVec_add, mulVec_sum, mulVec_smul, step_live, smul_add, smul_smul, smul_smul,
    tail_step d m, coin, ratio_first, ratio_second, sum_range_succ, add_assoc]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [mulVec_smul, step_past _ _ (mem_range.mp hk)]

theorem upto_length (n m : ℕ) (hm : m ≤ n) : (upto d hd n m hm).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [upto, ih]

theorem ladder_length (n : ℕ) : (ladder d hd n).length = n := upto_length d hd n n le_rfl

theorem upto_ket (n m : ℕ) (hm : m ≤ n) (h : ∑ k ∈ range (n + 1), d k = 1) :
    Code.eval (upto d hd n m hm) *ᵥ ket 0 = prefixState d n m := by
  induction m with
  | zero =>
    have he : tail n d 0 = 1 := by simpa [tail, Nat.Ico_zero_eq_range] using h
    simp [upto, prefixState, he, word_zero]
  | succ m ih =>
    rw [upto]
    simp only [Code.eval_append, Code.eval_cons, Code.eval_nil, one_mul, ← mulVec_mulVec, ih]
    exact step_state d hd ⟨m, hm⟩

theorem ladder_ket (n : ℕ) (h : ∑ k ∈ range (n + 1), d k = 1) :
    Code.eval (ladder d hd n) *ᵥ ket 0 =
      ∑ k : Fin (n + 1), (Real.sqrt (d k.val) : ℂ) • ket (encode n k) := by
  rw [ladder, upto_ket d hd _ _ _ h, prefixState, tail_end,
    ← sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  rfl

end CoulombDynamics.Partition.Wall
