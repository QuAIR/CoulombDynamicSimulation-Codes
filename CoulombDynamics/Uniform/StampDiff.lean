module

public import CoulombDynamics.Uniform.DivideSample
public import CoulombDynamics.Uniform.MachineCost
public import CoulombDynamics.Uniform.Words

/-!
# Constructing a segment answer from adjacent absolute time stamps

Read each absolute time with two guard bits. The uncertainty in their
difference is at most two fine units. Rounding to the nearest multiple
of four costs at most two more, including for negative input codes.
-/

@[expose] public section

namespace CoulombDynamics.Uniform

open CoulombDynamics.Frame Model

/-- Ties go towards positive infinity. -/
def stampDiff (x y : ℤ) : ℤ := (y-x+2)/4

theorem stampDiff_round (x y : ℤ) :
    -2 ≤ y-x-4*stampDiff x y ∧ y-x-4*stampDiff x y ≤ 1 := by
  unfold stampDiff
  omega

theorem stampDiff_bounds {x y : ℤ} {w : ℕ} (hx : x.natAbs ≤ 2^w) (hy : y.natAbs ≤ 2^w) :
    (y-x).natAbs ≤ 2^(w+1) ∧ (y-x+2).natAbs ≤ 2^(w+2) ∧
    (stampDiff x y).natAbs ≤ 2^w := by
  have hw : 0 < 2^w := by positivity
  rw [pow_succ, pow_succ _ (w+1), pow_succ]
  unfold stampDiff
  omega

noncomputable section

variable {t h : ℝ} {b L : ℕ}

/-- The samples may be independent, even when the time stamps coincide. -/
def intervalSample (x : DyadicSample (b+2) t) (y : DyadicSample (b+2) (t+h)) :
    DyadicSample b h where
  code := stampDiff x.code y.code
  close := by
    have hp : 0 < (2:ℝ)^b := by positivity
    have scaled {u : ℝ} (s : DyadicSample (b+2) u) :
        |u * ((2:ℝ)^b * 2^2) - s.code| ≤ 1 := by
      have hu : 0 < (2:ℝ)^(b+2) := by positivity
      have hs := s.close
      rw [unitError,le_div_iff₀ hu,← abs_of_pos hu,← abs_mul,
        gridValue,sub_mul,div_mul_cancel₀ _ hu.ne',pow_add] at hs
      exact hs
    have h₁ := abs_le.mp (scaled x)
    have h₂ := abs_le.mp (scaled y)
    have h₃ : (-2:ℝ) ≤ y.code - (x.code:ℝ) - 4*stampDiff x.code y.code ∧
        (y.code:ℝ) - x.code - 4*stampDiff x.code y.code ≤ 1 := by
      exact_mod_cast stampDiff_round x.code y.code
    rw [unitError,le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,
      gridValue,sub_mul,div_mul_cancel₀ _ hp.ne',abs_le]
    constructor <;> linarith

@[simp] theorem intervalSample_code
    (x : DyadicSample (b+2) t) (y : DyadicSample (b+2) (t+h)) :
    (intervalSample x y).code = stampDiff x.code y.code := rfl

end

namespace StampMachine

open Machine

/-- A signed integer uses separate nonnegative and negative parts. -/
def input (x y : ℤ) : Bool × Bool → ℕ
  | (false,false) => x.toNat
  | (false,true) => (-x).toNat
  | (true,false) => y.toNat
  | (true,true) => (-y).toNat

def read (z : Bool × Bool → ℕ) : ℤ := (z (false,false) : ℤ) - z (false,true)

def plus : Expr (Bool × Bool) :=
  .binary .add (.binary .add (.get (true,false)) (.get (false,true))) (.lit 2)

def minus : Expr (Bool × Bool) :=
  .binary .add (.get (false,false)) (.get (true,true))

/-- Natural subtraction saturates. For a negative numerator the
magnitude of its Euclidean quotient is rounded up. -/
def program : Bool × Bool → Expr (Bool × Bool)
  | (false,false) => .binary .div (.binary .sub plus minus) (.lit 4)
  | (false,true) => .binary .div (.binary .add (.binary .sub minus plus) (.lit 3)) (.lit 4)
  | (true,_) => .lit 0

theorem correct (x y : ℤ) : read (step program (input x y)) = stampDiff x y := by
  simp only [read, step, program, plus, minus, Expr.eval, Op.eval, input, stampDiff]
  omega

theorem input_le {x y : ℤ} {w : ℕ} (hx : x.natAbs ≤ 2^w) (hy : y.natAbs ≤ 2^w) :
    ∀ i, input x y i ≤ 2^w := by
  rintro ⟨_|_,_|_⟩ <;> simp only [input] <;> omega

def operations : ℕ := factor program

theorem execute {x y : ℤ} {w : ℕ} (hx : x.natAbs ≤ 2^w) (hy : y.natAbs ≤ 2^w) :
    read (tick program (width program w) (input x y)) = stampDiff x y ∧
    instructions program 1 ≤ operations ∧
    storage program w ≤ operations * (w+1) := by
  have hc := costs program 1 w
  rw [tick_eq program (input_le hx hy)]
  exact ⟨correct x y, by simpa only [Nat.mul_one,operations] using hc.1, hc.2⟩

end StampMachine

open Machine StampMachine

/-- Two absolute time words of magnitude at most two to the power L
suffice. The instruction bound does not depend on L or the accuracy. -/
theorem intervalSample_cost {t h : ℝ} {b L : ℕ}
    (x : DyadicSample (b+2) t) (y : DyadicSample (b+2) (t+h))
    (hx : |t| ≤ (2:ℝ)^L) (hy : |t+h| ≤ (2:ℝ)^L) :
    let w := L+1+(b+2)
    read (tick program (width program w) (input x.code y.code)) = (intervalSample x y).code ∧
    instructions program 1 ≤ operations ∧ storage program w ≤ operations * (w+1) :=
  execute (sample_code_bound x hx) (sample_code_bound y hy)

end CoulombDynamics.Uniform
