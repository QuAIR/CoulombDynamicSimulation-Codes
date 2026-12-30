module

public import CoulombDynamics.Leaf.Scaled

/-!
# Attenuations and signed products

Band multipliers are applied to the full path endpoints. The sign of
the energy difference is kept, and the lower band boundary is open.
A single bit chooses between the two commutator directions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

namespace Scaled

variable {ι α β : Type*} [DecidableEq ι] [Fintype α] [Fintype β]
  {a b r s : ℝ} {X Y : Matrix ι ι ℂ} {E : ι → ℝ}

def unused (β : Type*) [Fintype β] [Nonempty β] (B : Scaled ι α a X) :
    Scaled ι (β × α) a X :=
  ⟨Channel.select (fun _ : β => B.path), by
    rw [Channel.matrix_select, average_const, B.eval]⟩

def factor (B : Scaled ι α a X) (t : ℝ) : Scaled ι α (t*a) (t • X) :=
  ⟨B.path, by rw [← smul_smul, B.eval]⟩

def neg (B : Scaled ι α a X) : Scaled ι α a (-X) :=
  (B.attenuate (-1) (by simp)).cast rfl (by simp)

def add (B : Scaled ι α a X) (C : Scaled ι α a Y) : Scaled ι (Fin 2 × α) (2*a) (X+Y) :=
  ⟨Channel.select (fun i : Fin 2 => if i = 0 then B.path else C.path), by
    rw [Channel.matrix_select, average, Fin.sum_univ_two]
    simp only [ite_true, one_ne_zero, ite_false, Fintype.card_fin, Nat.cast_ofNat,
      smul_smul, show (2:ℝ)*a*2⁻¹ = a by ring, smul_add, B.eval, C.eval]⟩

def bracket [Fintype ι] (B : Scaled ι α a X) (C : Scaled ι β b Y) :
    Scaled ι (Fin 2 × α × β) (2*a*b) (Frame.bracket X Y) :=
  let left := (B.mul C).rename (Equiv.prodComm _ _)
  let right := (C.mul B).cast (mul_comm b a) rfl
  (left.add right.neg).cast (by ring) (by rw [Frame.bracket, sub_eq_add_neg])

def pass (E : ι → ℝ) (r : ℝ) (B : Scaled ι α a X) :
    Scaled ι α a (Frame.pass E r X) :=
  (B.filter (fun i j => if |E i - E j| ≤ r then 1 else 0)
    (by intro i j; split <;> simp)).cast rfl (by
      ext i j
      simp [pass_apply, ite_mul])

def shrink (B : Scaled ι α a (Frame.pass E s X)) (h : r ≤ s) :
    Scaled ι α a (Frame.pass E r X) :=
  (B.pass E r).cast rfl (by
    ext i j
    by_cases he : |E i - E j| ≤ r
    · simp [pass_apply, he, he.trans h]
    · simp [pass_apply, he])

def signedRatio (E : ι → ℝ) (r : ℝ) (i j : ι) : ℂ :=
  if r < |E i - E j| ∧ |E i - E j| ≤ 2*r then (r : ℂ) / ↑(E i - E j) else 0

omit [DecidableEq ι] in
theorem signedRatio_le (E : ι → ℝ) (hr : 0 < r) (i j : ι) : ‖signedRatio E r i j‖ ≤ 1 := by
  rw [signedRatio]
  split
  next h =>
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_one (hr.trans h.1)).mpr h.1.le
  · simp

def band (B : Scaled ι α a (Frame.pass E (2*r) X)) (hr : 0 < r) :
    Scaled ι α (a/r) (bandInv E r X) :=
  ((B.filter (signedRatio E r) (signedRatio_le _ hr)).factor r⁻¹).cast
    (by rw [inv_mul_eq_div]) (by
      ext i j
      rw [Matrix.smul_apply, Matrix.of_apply, bandInv_apply, signedRatio, pass_apply]
      split
      next h =>
        rw [ite_eq_left h.2, Complex.real_smul, Complex.ofReal_inv,
          ← mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ (by exact_mod_cast hr.ne')]
        ring
      · simp)

def lowShrink {w : ℝ} (B : Scaled ι α a (Frame.low E w X)) (h : r ≤ w^2) :
    Scaled ι α a (Frame.pass E r X) :=
  shrink (s := w^2) B h

def averageBlock [Nonempty β] {Z : β → Matrix ι ι ℂ} (F : ∀ i, Scaled ι α a (Z i)) :
    Scaled ι (β × α) a (average Z) :=
  ⟨Channel.select (fun i => (F i).path), by
    rw [Channel.matrix_select, average, average, smul_comm, Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => (F i).eval)⟩

end Scaled
end CoulombDynamics.Leaf
