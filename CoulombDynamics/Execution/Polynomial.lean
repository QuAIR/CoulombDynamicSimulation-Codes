module

public import CoulombDynamics.Execution.Resources

/-!
# Composition of fixed overheads and absorption by the error budget
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution.Overhead

open Model

instance : Add Overhead := ⟨add⟩
instance : Mul Overhead := ⟨mul⟩
instance : Pow Overhead ℕ := ⟨power⟩
instance (n : ℕ) : OfNat Overhead n := ⟨const n⟩

@[simp] theorem plus_eval (p q : Overhead) (j : ℕ) : (p+q) j = p j + q j := rfl
@[simp] theorem times_eval (p q : Overhead) (j : ℕ) : (p*q) j = p j * q j := rfl
@[simp] theorem pow_eval (p : Overhead) (k j : ℕ) : (p^k) j = p j ^ k := rfl
@[simp] theorem numeral_eval (n j : ℕ) : (OfNat.ofNat n : Overhead) j = n := rfl

def compose (q : Overhead) (p : Overhead) : Overhead :=
  match p with
  | .const n => .const n
  | .input => q
  | .add p r => compose q p + compose q r
  | .mul p r => compose q p * compose q r
  | .power p n => compose q p ^ n

@[simp] theorem compose_apply (q p : Overhead) (j : ℕ) : compose q p j = p (q j) := by
  induction p <;> simp_all [compose]

def subst (p q : Overhead) := compose q p

@[simp] theorem subst_apply (p q : Overhead) (j : ℕ) : p.subst q j = p (q j) :=
  compose_apply _ _ _

theorem bounded_by_exp (p : Overhead) (k : ℕ) (hk : 0 < k) :
    ∃ a : ℕ, ∀ j : ℕ, (p j : ℝ) ≤ (a:ℝ)*Real.exp ((j:ℝ)/k) := by
  obtain ⟨C,d,h⟩ := p.polynomial
  refine ⟨C * (2*k)^d * d.factorial + p 0, fun j => ?_⟩
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_add,Nat.cast_zero,zero_div,Real.exp_zero,mul_one]
    exact le_add_of_nonneg_left (by positivity)
  have hk' : 0 < (k:ℝ) := by positivity
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hpow := Real.pow_div_factorial_le_exp _ (show 0 ≤ (j:ℝ)/k by positivity) d
  have he := (div_le_iff₀ (by positivity : (0:ℝ) < d.factorial)).mp hpow
  calc
    _ ≤ (C:ℝ) * ((j:ℝ)+1)^d := by exact_mod_cast h j
    _ ≤ (C:ℝ) * (2*k*((j:ℝ)/k))^d := by
      gcongr
      field_simp
      linarith
    _ = (C:ℝ)*(2*k)^d*((j:ℝ)/k)^d := by rw [mul_pow,mul_assoc]
    _ ≤ (C:ℝ)*(2*k)^d*(Real.exp ((j:ℝ)/k) * d.factorial) := by gcongr
    _ ≤ _ := by
      push_cast
      rw [add_mul]
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact le_of_eq (by ring)

theorem absorbed (p : Overhead) (k : ℕ) (hk : 0 < k) :
    ∃ a : ℕ, ∀ j : ℕ, a ≤ j → (p j : ℝ) ≤ Real.exp ((j:ℝ)/k) := by
  obtain ⟨a,ha⟩ := p.bounded_by_exp (2*k) (by omega)
  refine ⟨a*(2*k), fun j hj => ?_⟩
  refine (ha j).trans ?_
  have he : (a:ℝ) ≤ (j:ℝ)/(2*k) := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hj)
  push_cast
  have h' : (a:ℝ) ≤ Real.exp (j/(2*k)) := by linarith [Real.add_one_le_exp ((j:ℝ)/(2*k))]
  apply (mul_le_mul_of_nonneg_right h' (Real.exp_pos ((j:ℝ)/(2*k))).le).trans
  rw [← Real.exp_add]
  exact (congrArg Real.exp (show (j:ℝ)/(2*k) + j/(2*k) = j/k by ring)).le

end CoulombDynamics.Execution.Overhead
