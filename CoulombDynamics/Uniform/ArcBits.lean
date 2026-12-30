module

public import CoulombDynamics.Uniform.Height

/-!
# Register widths for the arctangent algorithm

Each unnormalised partial sum, including all power and reciprocal
operands, has quadratic bit length. No real floor operation is needed.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

namespace Height

theorem range {w : ℕ} (f : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, Height w (f i)) :
    Height ((w+1)*n) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; exact zero _
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.mul_succ,← Nat.add_assoc]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

theorem small_int (m : ℕ) : Height m m := of_nat m Nat.lt_two_pow_self.le

end Height

def termWidth (k : ℕ) := 3*(2*k+1)

theorem arc_term_height {m i k : ℕ} (hm : m ≤ 3) (hi : i < k) :
    Height (termWidth k)
      ((-1 : ℝ)^i * ((m:ℝ)⁻¹ ^ (2*i+1) / ((2*i+1:ℕ):ℝ))) := by
  have h := (Height.one 0).neg.pow i
  have hm' : Height 2 m := Height.of_nat _ (by omega)
  apply (h.mul ((hm'.inv.pow (2*i+1)).div (Height.small_int (2*i+1)))).mono
  unfold termWidth
  omega

theorem arc_height {m : ℕ} (hm : m ≤ 3) (k : ℕ) :
    Height ((termWidth k+1)*k) (partialArc m k : ℝ) := by
  rw [partialArc,Rat.cast_sum]
  apply Height.range
  intro i hi
  simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_inv,
    Rat.cast_neg,Rat.cast_one,Rat.cast_natCast]
  exact arc_term_height hm hi

def piWidth (b : ℕ) := 3+2*((termWidth (b+4)+1)*(b+4))

theorem pi_height (b : ℕ) : Height (piWidth b) (partialPi b : ℝ) := by
  rw [partialPi,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat]
  have ha := arc_height (m:=2) (by decide) (b+4)
  have hb := arc_height (m:=3) le_rfl (b+4)
  have hh : Height 2 4 := by simpa using Height.of_nat (w:=2) 4 (by decide)
  exact (hh.mul (ha.add hb)).mono (by unfold piWidth; omega)

theorem invPi_height (b : ℕ) : Height (piWidth b) ((1/partialPi b : ℚ) : ℝ) := by
  rw [Rat.cast_div,Rat.cast_one,one_div]
  exact (pi_height b).inv

end CoulombDynamics.Uniform
