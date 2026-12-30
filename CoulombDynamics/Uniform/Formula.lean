module

public import CoulombDynamics.Uniform.Fraction

/-!
# Finite expressions for the exact rational part of a logical pulse
-/

@[expose] public section
namespace CoulombDynamics.Uniform

inductive Formula
  | int (a : ℤ)
  | neg (p : Formula)
  | abs (p : Formula)
  | inv (p : Formula)
  | add (p q : Formula)
  | mul (p q : Formula)

namespace Formula

def eval : Formula → Fraction
  | .int n => .literal n
  | .neg p => p.eval.negative
  | .abs p => p.eval.magnitude
  | .inv p => p.eval.reciprocal
  | .add p q => p.eval.plus q.eval
  | .mul p q => p.eval.times q.eval

def cost : Formula → ℕ
  | .int n => Nat.clog 2 n.natAbs + 1
  | .neg p | .abs p | .inv p => p.cost+1
  | .add p q | .mul p q => p.cost+q.cost+1

theorem fits (p : Formula) : Fraction.Fits p.cost p.eval := by
  induction p with
  | int n =>
    exact (Fraction.fits_literal n (Nat.le_pow_clog (b:=2) (by decide) _)).mono (Nat.le_succ _)
  | neg _ h => exact h.negative.mono (Nat.le_succ _)
  | abs _ h => exact h.magnitude.mono (Nat.le_succ _)
  | inv _ h => exact h.reciprocal.mono (Nat.le_succ _)
  | add _ _ h k => exact h.plus k
  | mul _ _ h k => exact (h.times k).mono (Nat.le_succ _)

def natural (n : ℕ) := int n
def sub (p q : Formula) := p.add q.neg
def div (p q : Formula) := p.mul q.inv

theorem cost_natural {n b : ℕ} (h : n ≤ 2^b) : (natural n).cost ≤ b+1 := by
  simp only [natural,cost,Int.natAbs_natCast]
  exact Nat.add_le_add_right ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h) _

@[simp] theorem cost_sub (p q : Formula) : (p.sub q).cost = p.cost + q.cost + 2 := by
  rw [sub,cost,cost]
  omega

@[simp] theorem cost_div (p q : Formula) : (p.div q).cost = p.cost + q.cost + 2 := by
  rw [div,cost,cost]
  omega

@[simp] theorem eval_int (n : ℤ) : (int n).eval.value = n := Fraction.literal_value _

@[simp] theorem eval_natural (n : ℕ) : (natural n).eval.value = n := by simp [natural]

@[simp] theorem eval_neg (p : Formula) : p.neg.eval.value = -p.eval.value :=
  Fraction.negative_value _

@[simp] theorem eval_abs (p : Formula) : p.abs.eval.value = |p.eval.value| :=
  Fraction.magnitude_value _

@[simp] theorem eval_inv (p : Formula) : p.inv.eval.value = p.eval.value⁻¹ :=
  Fraction.reciprocal_value _

@[simp] theorem eval_mul (p q : Formula) : (p.mul q).eval.value = p.eval.value * q.eval.value :=
  Fraction.times_value _ _

@[simp] theorem eval_add (p q : Formula) : (p.add q).eval.value = p.eval.value + q.eval.value :=
  Fraction.plus_value p.fits.1 q.fits.1

@[simp] theorem eval_sub (p q : Formula) : (p.sub q).eval.value = p.eval.value - q.eval.value := by
  simp [sub,sub_eq_add_neg]

@[simp] theorem eval_div (p q : Formula) : (p.div q).eval.value = p.eval.value / q.eval.value := by
  simp [div,div_eq_mul_inv]

theorem height (p : Formula) : Height p.cost p.eval.value := p.fits.height

def product (f : ℕ → Formula) : ℕ → Formula
  | 0 => natural 1
  | n+1 => (product f n).mul (f n)

def total (f : ℕ → Formula) : ℕ → Formula
  | 0 => natural 0
  | n+1 => (total f n).add (f n)

variable (f : ℕ → Formula) {n b : ℕ}

@[simp] theorem eval_product (n : ℕ) :
    (product f n).eval.value = ∏ i ∈ Finset.range n, (f i).eval.value := by
  induction n with
  | zero => simp [product]
  | succ n ih => rw [product,eval_mul,Finset.prod_range_succ,ih]

@[simp] theorem eval_total (n : ℕ) :
    (total f n).eval.value = ∑ i ∈ Finset.range n, (f i).eval.value := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,eval_add,Finset.sum_range_succ,ih]

theorem cost_product (h : ∀ i < n, (f i).cost ≤ b) :
    (product f n).cost ≤ 1+n*(b+1) := by
  induction n with
  | zero => simp [product,natural,cost]
  | succ n ih =>
    rw [product,cost,Nat.succ_mul]
    have := ih fun i hi => h _ (by omega)
    have := h n (by omega)
    omega

theorem cost_total (h : ∀ i < n, (f i).cost ≤ b) :
    (total f n).cost ≤ 1+n*(b+1) := by
  induction n with
  | zero => simp [total,natural,cost]
  | succ n ih =>
    rw [total,cost,Nat.succ_mul]
    have := ih fun i hi => h _ (by omega)
    have := h n (by omega)
    omega

end Formula

end CoulombDynamics.Uniform
