module

public import CoulombDynamics.Uniform.Estimate
public import CoulombDynamics.Endpoints.Divisions

/-!
# Integer-only calibration of the precision budget
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

variable {b L n m : ℕ} {T ε : ℝ}

def probe (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | i+1 => let j := probe f i
           if accepts (f j) then j else j+1

theorem probe_state (f : ℕ → ℤ) (i : ℕ) :
    probe f i ≤ i ∧ (probe f i = i ∨ accepts (f (probe f i)) = true) := by
  induction i with
  | zero => exact ⟨le_rfl,.inl rfl⟩
  | succ i ih =>
    rw [probe]
    dsimp only
    split
    · rename_i h
      exact ⟨ih.1.trans (Nat.le_succ i),.inr h⟩
    rename_i h
    exact ⟨Nat.succ_le_succ ih.1,.inl (congrArg Nat.succ (ih.2.resolve_right h))⟩

theorem probe_accepts (s : ∀ k, DyadicSample k ε) (he : 0 < ε) (h : 1/ε ≤ 2^L) :
    let j := probe (fun k => (s k).code) (L+3)
    j ≤ L+3 ∧ accepts (s j).code = true := by
  obtain ⟨hj,hj'⟩ := probe_state (fun k => (s k).code) (L+3)
  refine ⟨hj,?_⟩
  rcases hj' with h₁|h₁
  · rw [h₁]
    exact tolerance_finishes _ he h
  exact h₁

theorem probe_stop (f : ℕ → ℤ) (i : ℕ) (h : accepts (f (probe f i)) = true) (k : ℕ) :
    probe f (i+k) = probe f i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,probe]; simp [ih,h]

def timeCode (z : ℤ) := (z+1).toNat

def toleranceCode (z : ℤ) := (z-1).toNat

def sizeNumerator (n m b : ℕ) (t e : ℤ) :=
  4*toleranceCode e + n*modes m*(1+timeCode t)*2^b

def calibration (n m b : ℕ) (t e : ℤ) : ℕ :=
  let d := toleranceCode e
  max 4 (Nat.clog 2 ((sizeNumerator n m b t e+d-1)/d))

theorem int_time (s : DyadicSample 0 T) (ht : 0 ≤ T) :
    (timeCode s.code : ℝ) = upward s := by
  have hs := ht.trans (upward_bound s).1
  simp only [upward,gridValue,pow_zero,div_one] at *
  have hc : 0 ≤ s.code+1 := by exact_mod_cast hs
  unfold timeCode
  exact_mod_cast Int.toNat_of_nonneg hc

theorem tolerance_pos (s : DyadicSample b ε) (h : accepts s.code = true) :
    0 < toleranceCode s.code := by
  have : 5 ≤ s.code := of_decide_eq_true h
  unfold toleranceCode
  omega

theorem int_tolerance (s : DyadicSample b ε) :
    s.down = (toleranceCode s.code : ℝ)/2^b := by
  rw [s.down_code,gridValue,toleranceCode]
  congr 1
  exact_mod_cast (show max 0 (s.code-1) = ((s.code-1).toNat : ℤ) by omega)

theorem ratio_size (n m : ℕ) (a : DyadicSample 0 T) (s : DyadicSample b ε)
    (ht : 0 ≤ T) (h : accepts s.code = true) :
    logSize n m (upward a) s.down =
      (sizeNumerator n m b a.code s.code : ℝ) / toleranceCode s.code := by
  have hd := tolerance_pos s h
  rw [logSize,← int_time a ht,int_tolerance,sizeNumerator]
  push_cast
  field_simp

theorem round_up (a d : ℕ) (hd : 0 < d) : ⌈(a:ℝ)/d⌉₊ = (a+d-1)/d := by
  have hh := FinalTime.subdivisions_exact a d hd 1
  simpa [FinalTime.subdivisions] using hh

theorem calibration_exact (n m : ℕ) (a : DyadicSample 0 T) (s : DyadicSample b ε)
    (ht : 0 ≤ T) (h : accepts s.code = true) :
    calibration n m b a.code s.code = budgetLog n m (upward a) s.down := by
  rw [budgetLog,ratio_size n m a s ht h,round_up _ _ (tolerance_pos s h)]
  rfl

end CoulombDynamics.Uniform
