module

public import CoulombDynamics.Partition.LongTree
public import CoulombDynamics.Uniform.Fraction
public import Mathlib.Algebra.Order.Floor.Div

/-!
# Integer indexing for the partition-tree clock

A nonnegative fraction fixes the step count. Any step can be queried
without preceding steps or an array of times. At zero duration the
count is zero and the default gap packet represents zero.
-/

@[expose] public section

namespace CoulombDynamics.Partition.Window.LongClock

open CoulombDynamics.Uniform

def divisions (Q : ℕ) (v : Fraction) := (393216*Q^2*v.num.natAbs+v.den-1)/v.den

def width (Q b : ℕ) := 19+2*Q+b

def lengthWord (Q : ℕ) (v : Fraction) :=
  v.times (Fraction.literal (divisions Q v)).reciprocal

def offsetWord (Q : ℕ) (v : Fraction) (i : ℕ) :=
  (Fraction.literal i).times (lengthWord Q v)

variable {Q b : ℕ} {v : Fraction}

theorem divisions_eq (Q : ℕ) (hv : v.Fits b) (ht : 0 ≤ v.value) :
    divisions Q v = count Q v.value := by
  have hd := hv.1
  have ht' : (v.num.natAbs : ℝ) / v.den = v.value := by
    simpa [Fraction.magnitude,Fraction.value] using (v.magnitude_value.trans (abs_of_nonneg ht))
  have h : (rate Q : ℝ)*v.value = ((393216*Q^2*v.num.natAbs:ℕ):ℝ)/v.den := by
    rw [← ht',← mul_div_assoc,← Nat.cast_mul]
    rfl
  apply eq_of_forall_ge_iff
  intro k
  rw [count,h,Nat.ceil_le,div_le_iff₀ (by positivity : (0:ℝ)<v.den),mul_comm (k:ℝ)]
  change (393216*Q^2*v.num.natAbs) ⌈/⌉ v.den ≤ k ↔ _
  rw [ceilDiv_le_iff_le_mul hd]
  exact_mod_cast Iff.rfl

theorem bounds (Q : ℕ) (hv : v.Fits b) :
    393216*Q^2*v.num.natAbs+v.den ≤ 2^(width Q b+1) ∧
      divisions Q v ≤ 2^width Q b := by
  have h : 393216*Q^2*v.num.natAbs ≤ 2^width Q b := by
    rw [width,pow_add,pow_add,Nat.mul_comm 2 Q,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 2)) hv.2.1
  have hd : v.den ≤ 2^width Q b :=
    hv.2.2.trans (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  refine ⟨by rw [pow_succ (2:ℕ) (width Q b)]; omega,?_⟩
  change _ ⌈/⌉ v.den ≤ _
  exact (ceilDiv_le_iff_le_mul hv.1).mpr (h.trans (Nat.le_mul_of_pos_left _ hv.1))

theorem words (Q : ℕ) (hv : v.Fits b) (ht : 0 ≤ v.value) :
    (lengthWord Q v).Fits (b+width Q b) ∧ (lengthWord Q v).value = gap Q v.value ∧
    ∀ i ≤ divisions Q v, (offsetWord Q v i).Fits (width Q b+(b+width Q b)) ∧
      (offsetWord Q v i).value = start Q v.value i := by
  have hd := (bounds Q hv).2
  have hs : (lengthWord Q v).Fits (b+width Q b) :=
    hv.times (Fraction.fits_literal _ (by simpa using hd)).reciprocal
  have he : (lengthWord Q v).value = gap Q v.value := by
    simp only [lengthWord,Fraction.times_value,Fraction.reciprocal_value,
      Fraction.literal_value,Int.cast_natCast,divisions_eq Q hv ht,gap,div_eq_mul_inv]
  refine ⟨hs,he,?_⟩
  intro i hi
  exact ⟨(Fraction.fits_literal _ (by simpa using hi.trans hd)).times hs,
    by simp [offsetWord,he,start]⟩

end CoulombDynamics.Partition.Window.LongClock


namespace CoulombDynamics.Partition.Window

open Execution ColorWord Model Matrix LongClock CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

/-- The arbitrary-duration theorem with a finite clock input. Both arguments
to the uniform leaf builder are read directly from the interval index. -/
theorem long_fraction (leaf height : Overhead) :
    ∃ q₀ : ℕ, 128 ≤ q₀ ∧ ∀ {n N Q P w H m g b : ℕ} {σ : Type} {v : Fraction} {ξ : ℝ},
    ∀ D : System n m g N w σ (Fin N),
      1 ≤ N → q₀ ≤ Q → Q+1 ≤ w → w ≤ H → H ≤ height Q →
      m ≤ 2^H → g ≤ 2^H → 1 ≤ P → P ≤ Q+1 →
      v.Fits b → 0 ≤ v.value → Real.log (2*(N:ℝ)+v.value) ≤ (Q:ℝ)/64 →
      0 ≤ ξ → ξ ≤ 1/256 → Bounded (2*N) P ξ v.value D.G →
      ∀ q : Fraction → Fraction → Program (LeafBus Q w m g ⊕ Fin (leaf H)),
      (∀ i < divisions Q v,
        let x := offsetWord Q v i
        let y := lengthWord Q v
        (q x y).length ≤ leaf H ∧
        Ready (D.restart x.value) Q P ξ y.value (Real.exp (-(Q:ℝ)/4)) (q x y)) →
      let u := Driver.budget leaf
      let E := encode (input D u H)
      let k := divisions Q v
      let d := k * (3^(treeDepth Q N+1) * u H)
      k ≤ 2^width Q b ∧ (lengthWord Q v).Fits (b+width Q b) ∧
      (∀ i < k, (offsetWord Q v i).Fits (width Q b+(b+width Q b))) ∧
      (k:ℝ) ≤ ((rate Q : ℝ)+1)*(1+v.value) ∧
      Fintype.card (Registers u H (2*N) w m g) ≤ 2*N*wireRate u H ∧
      ∃ a : Program (Registers u H (2*N) w m g),
        a.length ≤ k*(2*N*u H) ∧ RunsIn a d ∧ RunsIn (Program.inverse a) d ∧
        Nonempty (Walk (k*(2*N)) (2*u H+1) (u H+1) a) ∧
        Sends a 0 0 ∧
        ‖Program.eval a * E - E * path D.G v.value‖ ≤ Real.exp (-(Q:ℝ)/8) ∧
        ‖Program.eval (Program.inverse a) * E - E * (path D.G v.value)ᴴ‖ ≤
          Real.exp (-(Q:ℝ)/8) := by
  obtain ⟨q₀,h₀,h⟩ := long_tree leaf height
  refine ⟨q₀,h₀,?_⟩
  intro n N Q P w H m g b σ v ξ D hN hQ hw hw' hH hm hg hP hP' hv ht hlog hξ hξ' hb q hq
  have he := divisions_eq Q hv ht
  obtain ⟨hy,hey,hx⟩ := words Q hv ht
  refine ⟨(bounds Q hv).2,hy,fun i hi => (hx i hi.le).1,?_⟩
  rw [he]
  let q' (i : Fin (count Q v.value)) := q (offsetWord Q v i.val) (lengthWord Q v)
  have hi (i : Fin (count Q v.value)) : i.val < divisions Q v :=
    i.isLt.trans_eq he.symm
  refine h D hN hQ hw hw' hH hm hg hP hP' ht hlog hξ hξ' hb q'
    (fun i => (hq i.val (hi i)).1) ?_
  intro i
  rw [← (hx _ (hi i).le).2,← hey]
  exact (hq i.val (hi i)).2

end CoulombDynamics.Partition.Window
