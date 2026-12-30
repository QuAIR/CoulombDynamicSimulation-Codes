module

public import CoulombDynamics.Uniform.Height

/-!
# Bounded non-normalized arithmetic for gate specifications
-/

@[expose] public section
namespace CoulombDynamics.Uniform

/-- Numerator and denominator are stored separately. Inversion checks
the numerator before the swap, so even zero-probability branches have a
defined label. The evaluator never needs to compute a gcd. -/
structure Fraction where
  num : ℤ
  den : ℕ
  deriving DecidableEq

namespace Fraction

noncomputable def value (x : Fraction) : ℝ := (x.num:ℝ) / x.den

def Fits (b : ℕ) (x : Fraction) : Prop :=
  0 < x.den ∧ x.num.natAbs ≤ 2^b ∧ x.den ≤ 2^b

def literal (i : ℤ) : Fraction := ⟨i,1⟩
def negative (x : Fraction) : Fraction := ⟨-x.num,x.den⟩
def magnitude (x : Fraction) : Fraction := ⟨x.num.natAbs,x.den⟩
def plus (x y : Fraction) : Fraction :=
  ⟨x.num*y.den+x.den*y.num,x.den*y.den⟩
def times (x y : Fraction) : Fraction := ⟨x.num*y.num,x.den*y.den⟩
def reciprocal (x : Fraction) : Fraction :=
  if x.num = 0 then literal 0
  else ⟨if 0 < x.num then (x.den:ℤ) else -(x.den:ℤ),x.num.natAbs⟩

variable {x y : Fraction} {b c : ℕ}

theorem Fits.height (h : Fits b x) : Height b x.value :=
  ⟨x.num,x.den,h.1,h.2.1,h.2.2,rfl⟩

theorem Fits.mono (h : Fits b x) (hbc : b ≤ c) : Fits c x :=
  ⟨h.1,h.2.1.trans (Nat.pow_le_pow_right (by decide) hbc),
    h.2.2.trans (Nat.pow_le_pow_right (by decide) hbc)⟩

theorem fits_literal (a : ℤ) (h : a.natAbs ≤ 2^b) : Fits b (literal a) :=
  ⟨Nat.zero_lt_one,h,one_le_pow₀ (by decide)⟩

theorem Fits.negative (h : Fits b x) : Fits b x.negative :=
  ⟨h.1,by simpa [Fraction.negative] using h.2.1,h.2.2⟩

theorem Fits.magnitude (h : Fits b x) : Fits b x.magnitude :=
  ⟨h.1,by simpa only [Fraction.magnitude, Int.natAbs_natCast] using h.2.1,h.2.2⟩

theorem Fits.times (h : Fits b x) (k : Fits c y) : Fits (b+c) (x.times y) := by
  refine ⟨Nat.mul_pos h.1 k.1,?_,?_⟩
  · rw [Fraction.times,Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul h.2.1 k.2.1
  · rw [pow_add]
    exact Nat.mul_le_mul h.2.2 k.2.2

theorem Fits.plus (h : Fits b x) (k : Fits c y) : Fits (b+c+1) (x.plus y) := by
  refine ⟨Nat.mul_pos h.1 k.1,(Int.natAbs_add_le _ _).trans ?_,?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,pow_succ,pow_add,Nat.mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul h.2.1 k.2.2) (Nat.mul_le_mul h.2.2 k.2.1)
  · rw [pow_succ,pow_add,Nat.mul_two]
    exact (Nat.mul_le_mul h.2.2 k.2.2).trans (Nat.le_add_right _ _)

theorem Fits.reciprocal (h : Fits b x) : Fits b x.reciprocal := by
  rw [Fraction.reciprocal]
  split
  · exact fits_literal _ (Nat.zero_le _)
  next he =>
    refine ⟨Int.natAbs_pos.mpr he,?_,h.2.1⟩
    dsimp only
    split <;> simpa using h.2.2

@[simp] theorem literal_value (i : ℤ) : (literal i).value = i := by simp [value,literal]

@[simp] theorem negative_value (x : Fraction) : x.negative.value = -x.value := by
  simp [value,negative,neg_div]

@[simp] theorem magnitude_value (x : Fraction) : x.magnitude.value = |x.value| := by
  simp [value,magnitude,abs_div]

@[simp] theorem times_value (x y : Fraction) : (x.times y).value = x.value * y.value := by
  simp [value,times,div_mul_div_comm]

theorem plus_value (h : 0 < x.den) (k : 0 < y.den) : (x.plus y).value = x.value + y.value := by
  simp only [value,plus,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  exact (div_add_div _ _ (by positivity) (by positivity)).symm

@[simp] theorem reciprocal_value (x : Fraction) : x.reciprocal.value = x.value⁻¹ := by
  rw [reciprocal]
  split
  next he => simp [value,literal,he]
  next he =>
    simp only [value,inv_div,Nat.cast_natAbs,Int.cast_abs]
    split
    next h => rw [abs_of_pos (by exact_mod_cast h : (0:ℝ) < x.num)]; simp
    next h =>
      have ha : x.num < 0 := by omega
      rw [abs_of_neg (by exact_mod_cast ha : (x.num:ℝ) < 0)]
      simp

end Fraction

end CoulombDynamics.Uniform
