module

public import CoulombDynamics.Uniform.Formula
public import CoulombDynamics.Partition.Interpolation

/-!
# Integer evaluation of the interpolation weights
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Coefficients

open CoulombDynamics.Partition Formula

variable {B A K j i : ℕ}

def palette (B A i : ℕ) := natural (if i = 0 then B else B*A*i^2)

def factor (B A j i : ℕ) :=
  if i ≠ j then
    ((natural 1).sub (palette B A i)).div ((palette B A j).sub (palette B A i))
  else natural 1

def coefficient (B A K j : ℕ) := Formula.product (factor B A j) K

@[simp] theorem palette_value (B A i : ℕ) :
    (palette B A i).eval.value = node B A i := by
  rw [palette,eval_natural,node]
  cases i <;> simp [colorNode]

@[simp] theorem factor_value (B A j i : ℕ) :
    (factor B A j i).eval.value =
      if i ≠ j then (1 - node B A i) / (node B A j - node B A i) else 1 := by
  by_cases h : i ≠ j <;> simp [factor,h]

@[simp] theorem coefficient_value (B A K j : ℕ) :
    (coefficient B A K j).eval.value = weight B A K j := by
  simp only [coefficient,eval_product,factor_value,weight]

def nodeSize (B A K : ℕ) := B+B*A*K^2+1

def weightCost (B A K : ℕ) := 1+K*(3*nodeSize B A K+8)

theorem palette_cost (B A : ℕ) (hi : i < K) :
    (palette B A i).cost ≤ nodeSize B A K := by
  apply cost_natural
  refine le_trans ?_ Nat.lt_two_pow_self.le
  split
  · omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi.le _)).trans (Nat.le_add_left _ _)

theorem factor_cost (B A : ℕ) (hj : j < K) (hi : i < K) :
    (factor B A j i).cost ≤ 3*nodeSize B A K+7 := by
  have h₁ := palette_cost B A hi
  have h₂ := palette_cost B A hj
  have he : (natural 1).cost = 1 := by decide
  rw [factor]
  split
  · rw [cost_div,cost_sub,cost_sub,he]
    omega
  omega

theorem coefficient_cost (B A : ℕ) (hj : j < K) :
    (coefficient B A K j).cost ≤ weightCost B A K :=
  cost_product _ (b:=3*nodeSize B A K+7) (fun _ hi => factor_cost B A hj hi)

theorem negative_iff (p : Formula) : p.eval.num < 0 ↔ p.eval.value < 0 := by
  have hd : (0:ℝ) < p.eval.den := by exact_mod_cast p.fits.1
  rw [Fraction.value,div_lt_iff₀ hd,zero_mul]
  simp

def negative (B A K j : ℕ) := decide ((coefficient B A K j).eval.num < 0)

theorem negative_correct (B A K j : ℕ) : negative B A K j ↔ weight B A K j < 0 := by
  rw [negative,decide_eq_true_eq,negative_iff,coefficient_value]

end CoulombDynamics.Uniform.Coefficients
