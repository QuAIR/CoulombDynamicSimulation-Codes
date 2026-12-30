module

public import Mathlib

/-!
# Two-sided absolute entry estimates

An entry bound pays for the two directional preparations. It is preserved
by attenuations, including those depending on both endpoints. The induced
Euclidean operator norm follows by the finite Schur test.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


variable {ι : Type*} [Fintype ι]

/-- Absolute row and column sums with a common nonnegative upper bound. -/
structure EntryBound (X : Matrix ι ι ℂ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  row : ∀ i, ∑ j, ‖X i j‖ ≤ a
  col : ∀ j, ∑ i, ‖X i j‖ ≤ a

namespace EntryBound

variable {X Y : Matrix ι ι ℂ} {a b : ℝ}

theorem zero : EntryBound (0 : Matrix ι ι ℂ) 0 :=
  ⟨le_rfl, by simp, by simp⟩

theorem mono (h : EntryBound X a) (hab : a ≤ b) : EntryBound X b :=
  ⟨h.nonneg.trans hab, fun i => (h.row i).trans hab, fun j => (h.col j).trans hab⟩

theorem hermitian (ha : 0 ≤ a) (hX : Xᴴ = X) (h : ∀ j, ∑ i, ‖X i j‖ ≤ a) :
    EntryBound X a := by
  refine ⟨ha, ?_, h⟩
  intro i
  have he (j : ι) : ‖X i j‖ = ‖X j i‖ := by
    calc
      _ = ‖Xᴴ i j‖ := by rw [hX]
      _ = _ := by simp
  simp_rw [he]
  exact h i

theorem adjoint (h : EntryBound X a) : EntryBound Xᴴ a :=
  ⟨h.nonneg, fun i => by simpa using h.col i, fun j => by simpa using h.row j⟩

theorem attenuate (h : EntryBound X a) (hy : ∀ i j, ‖Y i j‖ ≤ ‖X i j‖) : EntryBound Y a :=
  ⟨h.nonneg, fun i => (Finset.sum_le_sum fun j _ => hy i j).trans (h.row i),
    fun j => (Finset.sum_le_sum fun i _ => hy i j).trans (h.col j)⟩

theorem scale (h : EntryBound X a) (hb : 0 ≤ b)
    (hy : ∀ i j, ‖Y i j‖ ≤ b * ‖X i j‖) : EntryBound Y (b * a) := by
  refine ⟨mul_nonneg hb h.nonneg, ?_, ?_⟩
  · intro i
    apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => hy i j).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.row i) hb
  · intro j
    apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => hy i j).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.col j) hb

theorem smul_complex (h : EntryBound X a) (z : ℂ) : EntryBound (z • X) (‖z‖ * a) :=
  h.scale (norm_nonneg z) (fun i j => by simp)

theorem smul_real (h : EntryBound X a) (hb : 0 ≤ b) : EntryBound (b • X) (b * a) :=
  h.scale hb (fun i j => by simp [Real.norm_of_nonneg hb])

theorem neg (h : EntryBound X a) : EntryBound (-X) a :=
  h.attenuate fun i j => by simp

theorem add (h : EntryBound X a) (hy : EntryBound Y b) : EntryBound (X + Y) (a + b) := by
  refine ⟨add_nonneg h.nonneg hy.nonneg, ?_, ?_⟩
  · intro i
    simp only [Matrix.add_apply]
    apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => norm_add_le (X i j) (Y i j)).trans
    rw [Finset.sum_add_distrib]
    exact add_le_add (h.row i) (hy.row i)
  · intro j
    simp only [Matrix.add_apply]
    apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => norm_add_le (X i j) (Y i j)).trans
    rw [Finset.sum_add_distrib]
    exact add_le_add (h.col j) (hy.col j)

theorem sub (h : EntryBound X a) (hy : EntryBound Y b) : EntryBound (X - Y) (a + b) := by
  rw [sub_eq_add_neg]
  exact h.add hy.neg

theorem sum {α : Type*} {s : Finset α} {Z : α → Matrix ι ι ℂ} {c : α → ℝ}
    (h : ∀ i ∈ s, EntryBound (Z i) (c i)) : EntryBound (∑ i ∈ s, Z i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (ι := ι))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_const {α : Type*} {s : Finset α} {Z : α → Matrix ι ι ℂ}
    (h : ∀ i ∈ s, EntryBound (Z i) a) : EntryBound (∑ i ∈ s, Z i) (s.card * a) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using sum (c := fun _ => a) h

theorem mul (h : EntryBound X a) (hy : EntryBound Y b) : EntryBound (X * Y) (a * b) := by
  have hxy i j : ‖(X * Y) i j‖ ≤ ∑ k, ‖X i k‖ * ‖Y k j‖ := by
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
  refine ⟨mul_nonneg h.nonneg hy.nonneg, ?_, ?_⟩
  · intro i
    apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => hxy i j).trans
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.row i) hy.nonneg)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hy.row k) (norm_nonneg _)
  · intro j
    apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => hxy i j).trans
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hy.col j) h.nonneg)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h.col k) (norm_nonneg _)

theorem mulVec_row (h : EntryBound X a) (v : ι → ℂ) (i : ι) :
    ‖(X *ᵥ v) i‖^2 ≤ a * ∑ j, ‖X i j‖ * ‖v j‖^2 := by
  rw [Matrix.mulVec, dotProduct]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp_rw [norm_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.row i) (by positivity))
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => norm_nonneg _)
    (fun _ _ => by positivity)
  intro j _
  exact le_of_eq (by ring)

theorem opNorm [DecidableEq ι] (h : EntryBound X a) : ‖X‖ ≤ a := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ h.nonneg fun v => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.nonneg (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  change ∑ i, ‖(X *ᵥ (v : ι → ℂ)) i‖^2 ≤ _
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => h.mulVec_row v i).trans
  rw [← Finset.mul_sum, Finset.sum_comm, sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h.col j) (by positivity)

end EntryBound
end CoulombDynamics.Frame
