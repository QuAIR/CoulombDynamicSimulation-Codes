module

public import CoulombDynamics.Uniform.Input
public import CoulombDynamics.Uniform.MachineCost

/-!
# Prefix-time samples from a single pass over the gaps

For at most `2^a` gaps the extra `a+1` digits cover all accumulated
input errors and one final rounding to nearest. All additions use
nonnegative integers. A signed output at a negative endpoint is
obtained by negating the final code.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Clock

open Model CoulombDynamics.Frame

variable {a b k j z : ℕ} {t h : ℝ}

structure Acc (b : ℕ) (t : ℝ) (k z : ℕ) : Prop where
  positive : 0 ≤ t
  close : |t * 2^b - z| ≤ (k:ℝ)

theorem start (b : ℕ) : Acc b 0 0 0 := by constructor <;> simp

theorem scaled (v : DyadicSample b t) : |t * 2^b - (v.code:ℝ)| ≤ 1 := by
  have hu := v.close
  generalize v.code = y at hu ⊢
  have hp : 0 < (2:ℝ)^b := by positivity
  rw [gridValue,unitError,← mul_div_cancel_right₀ t hp.ne',← sub_div,
      abs_div,abs_of_pos hp] at hu
  exact (div_le_div_iff_of_pos_right hp).mp hu

theorem input (v : DyadicSample b t) (ht : 0 ≤ t) :
    Acc b t 1 v.code.toNat := by
  refine ⟨ht,?_⟩
  rw [Nat.cast_one]
  have he := scaled v
  by_cases h : 0 ≤ v.code
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
    exact he
  have hc : (v.code:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
  rw [Int.toNat_eq_zero.mpr (by omega),Nat.cast_zero,sub_zero,abs_of_nonneg (by positivity)]
  linarith [(abs_le.mp he).2]

theorem Acc.add (u : Acc b t k z) (v : Acc b h 1 j) : Acc b (t+h) (k+1) (z+j) := by
  refine ⟨add_nonneg u.positive v.positive,?_⟩
  have he := add_le_add u.close v.close
  rw [Nat.cast_add,Nat.cast_add,add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans he

theorem repeated (v : DyadicSample b h) (hh : 0 ≤ h) (i : ℕ) :
    Acc b (i*h) i (i*v.code.toNat) := by
  refine ⟨by positivity,?_⟩
  rw [Nat.cast_mul,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg i)]
  exact mul_le_of_le_one_right (by positivity) (by simpa using (input v hh).close)

def rounded (a z : ℕ) := (z+2^a)/(2^a*2)

theorem discrepancy (a z : ℕ) :
    |(z:ℝ) - (rounded a z:ℝ)*((2:ℝ)^a*2)| ≤ (2:ℝ)^a := by
  have hm := Nat.mod_lt (z+2^a) (by positivity : 0 < 2^a*2)
  have he := Nat.div_add_mod (z+2^a) (2^a*2)
  have hr : rounded a z*(2^a*2) ≤ z+2^a ∧ z ≤ rounded a z*(2^a*2)+2^a := by
    rw [rounded,Nat.mul_comm ((z+2^a)/(2^a*2))]
    omega
  rw [abs_le,neg_le_sub_iff_le_add,sub_le_iff_le_add]
  constructor
  · exact_mod_cast hr.1
  rw [add_comm]
  exact_mod_cast hr.2

theorem Acc.round (v : Acc (b+a+1) t k z) (hk : k ≤ 2^a) :
    |t - gridValue b (rounded a z : ℤ)| ≤ unitError b := by
  have hp : 0 < (2:ℝ)^b := by positivity
  rw [gridValue,unitError,Int.cast_natCast,← mul_div_cancel_right₀ t hp.ne',← sub_div,
      abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp]
  have he : |t*2^(b+a+1) - z| ≤ (2:ℝ)^a :=
    v.close.trans (by exact_mod_cast hk)
  have ht := (abs_sub_le (t*2^(b+a+1)) z ((rounded a z:ℝ)*(2^a*2))).trans
    (add_le_add he (discrepancy a z))
  rw [pow_succ,pow_add,← mul_assoc,← mul_assoc,
      show t * 2^b * 2^a * 2 - (rounded a z:ℝ)*(2^a*2) =
        (t * 2^b - rounded a z) * (2^a*2) by ring,
      abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^a*2)] at ht
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^a*2)).mp (ht.trans_eq (by ring))

def Acc.sample (v : Acc (b+a+1) t k z) (hk : k ≤ 2^a) : DyadicSample b t :=
  ⟨rounded a z,v.round hk⟩

def negate (x : DyadicSample b t) : DyadicSample b (-t) :=
  ⟨-x.code,by
    rw [gridValue,Int.cast_neg,neg_div,neg_sub_neg,abs_sub_comm]
    exact x.close⟩

end CoulombDynamics.Uniform.Clock
