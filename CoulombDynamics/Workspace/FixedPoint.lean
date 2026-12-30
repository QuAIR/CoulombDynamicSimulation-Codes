module

public import CoulombDynamics.Workspace.Signed
public import CoulombDynamics.Workspace.Divide
public import CoulombDynamics.Model.Precision

/-!
# Finite-precision ratios with truncation toward zero
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution Model

variable {w : ℕ}

def scaleUp (w b : ℕ) : Network (Fin w) (Fin (w+b)) :=
  ((resize w (w+b)).fork (constant _ (digits (w+b) (2^b)))).thenNet (mul (w+b))

theorem value_scaleUp (x : Word w) (b : ℕ) :
    value ((scaleUp w b).run x) = value x * 2^b := by
  rw [scaleUp, run_thenNet, run_fork, run_constant, value_mul, value_resize _ (by omega),
    value_digits, Nat.mul_mod_mod]
  apply Nat.mod_eq_of_lt
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right (value_lt x) (by positivity)

def ratio (w b : ℕ) : Network (Signed w ⊕ Fin w) (Signed (w+b)) :=
  let a := (route (Sum.inl ∘ Sum.inr)).thenNet (scaleUp w b)
  let d := (route Sum.inr).thenNet (resize w (w+b))
  (bit (.inl (.inl ()))).fork ((a.fork d).thenNet (div (w+b)))

theorem signedValue_ratio (x : Bits (Signed w)) (d : Word w) (hd : 0 < value d) (b : ℕ) :
    signedValue ((ratio w b).run (Sum.elim x d)) =
      polarity (sign x) (value (magnitude x) * 2^b / value d) := by
  have he := value_resize d (show w ≤ w+b by omega)
  change polarity (sign x) (value ((div (w+b)).run (Sum.elim
    ((scaleUp w b).run (magnitude x)) ((resize w (w+b)).run d)))) = _
  rw [value_div _ _ (he.symm ▸ hd), value_scaleUp, he]

theorem ratio_error_nat (a d b : ℕ) (hd : 0 < d) :
    |(a:ℝ) / d - ((a * 2^b / d : ℕ) : ℝ) / 2^b| < 1 / (2:ℝ)^b := by
  let r := a * 2^b % d
  let q := a * 2^b / d
  have hx : (d:ℝ)*q + r = (a:ℝ) * 2^b := by
    exact_mod_cast (Nat.div_add_mod (a*2^b) d)
  have hr : (r:ℝ) < d := by exact_mod_cast (Nat.mod_lt (a*2^b) hd)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he : (a:ℝ) / d - (q:ℝ) / 2^b = (r:ℝ) / (d * (2:ℝ)^b) := by
    field_simp
    linarith
  rw [he, abs_of_nonneg (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul]
  exact mul_lt_mul_of_pos_right hr (by positivity)

theorem ratio_error (x : Bits (Signed w)) (d : Word w) (hd : 0 < value d) (b : ℕ) :
    |(signedValue x : ℝ) / value d -
      gridValue b (signedValue ((ratio w b).run (Sum.elim x d)))| < 1 / (2:ℝ)^b := by
  rw [signedValue_ratio _ _ hd, gridValue, signedValue]
  have h := ratio_error_nat (value (magnitude x)) (value d) b hd
  unfold polarity
  split
  · rw [Int.cast_neg, Int.cast_neg, neg_div, neg_div, neg_sub_neg,
      abs_sub_comm, Int.cast_natCast, Int.cast_natCast]
    exact h
  · simpa only [Int.cast_natCast] using! h

theorem size_scaleUp (w b : ℕ) :
    (scaleUp w b).size ≤ 13*(w+b)^3 + 81*(w+b)^2 + 25*(w+b) := by
  simp [scaleUp]
  have := size_mul (w+b)
  omega

theorem size_ratio (w b : ℕ) :
    (ratio w b).size ≤ 27*(w+b)^3 + 215*(w+b)^2 + 68*(w+b) + 1 := by
  simp [ratio]
  have := size_div (w+b)
  have := size_scaleUp w b
  omega

end CoulombDynamics.Workspace.Network
