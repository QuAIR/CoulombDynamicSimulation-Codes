module

public import CoulombDynamics.Frame.Packing

/-!
# Kinetic energy changes are local

The kinetic prefactor is an explicit argument to every test. The only
condition used for enumeration is that the prefactor times the squared
side length is at least four.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open CoulombDynamics.Model


variable {n m g : ℕ}

/-- One real prefactor, shared by gap comparisons and by free evolution. -/
def energy (κ : ℝ) (x : Config n m g) := κ * ∑ i, Model.sq (idx (x i).1)

def physicalPrefactor (p : Parameters) := 2 * Real.pi ^ 2 / p.side ^ 2

theorem energy_physical (p : Parameters) (x : Config n m g) :
    energy (physicalPrefactor p) x = Model.kinetic p x := rfl

theorem prefactor_lower (p : Parameters) : 4 ≤ physicalPrefactor p * p.side ^ 2 := by
  rw [physicalPrefactor, div_mul_cancel₀ _ (pow_ne_zero 2 p.side_pos.ne')]
  nlinarith [Real.pi_gt_three]

theorem energy_bound {κ : ℝ} (hκ : 0 ≤ κ) (x : Config n m g) :
    0 ≤ energy κ x ∧ energy κ x ≤ κ * (n * (3 * (m : ℝ)^2)) := by
  constructor
  · exact mul_nonneg hκ (Finset.sum_nonneg fun _ _ => Model.sq_nonneg _)
  · apply mul_le_mul_of_nonneg_left _ hκ
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ =>
      sq_bound (x i).1

theorem energy_gap_bound {κ : ℝ} (hκ : 0 ≤ κ) (x y : Config n m g) :
    |energy κ x - energy κ y| ≤ κ * (n * (3 * (m : ℝ)^2)) := by
  obtain ⟨hx, hx'⟩ := energy_bound hκ x
  obtain ⟨hy, hy'⟩ := energy_bound hκ y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Relative coordinate for an electron pair, with no division by two. -/
def pairRelative (i j : Fin n) (x : Config n m g) := idx (x i).1 - idx (x j).1

def sourceRelative (i : Fin n) (x : Config n m g) := idx (x i).1 + idx (x i).1

theorem pair_relative_out {i j : Fin n} (hij : i ≠ j) {v : Lattice} {x y : Config n m g}
    (h : Moves (kick i v - kick j v) x y) :
    pairRelative i j x = relativeOut (pairRelative i j y) v := by
  rw [pairRelative, pairRelative, (h i).2, (h j).2]
  funext k
  simp [kick, hij, hij.symm]
  ring

theorem source_relative_out {i : Fin n} {v : Lattice} {x y : Config n m g}
    (h : Moves (kick i v) x y) :
    sourceRelative i x = relativeOut (sourceRelative i y) v := by
  rw [sourceRelative, sourceRelative, (h i).2]
  funext k
  simp
  ring

theorem pair_gap (κ : ℝ) {i j : Fin n} (hij : i ≠ j) {v : Lattice} {x y : Config n m g}
    (h : Moves (kick i v - kick j v) x y) :
    κ * (Model.sq (relativeOut (pairRelative i j y) v) - Model.sq (pairRelative i j y)) =
      2 * (energy κ x - energy κ y) := by
  let F := fun k => Model.sq (idx (x k).1) - Model.sq (idx (y k).1)
  have he : ∑ k, F k = F i + F j := by
    rw [← Finset.sum_pair hij]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [F, (h k).2, kick, hk.1, hk.2]
  have h₁ : idx (x i).1 = idx (y i).1 + v := by
    simpa [kick, hij] using (h i).2
  have h₂ : idx (x j).1 = idx (y j).1 - v := by
    simpa [kick, hij.symm, sub_eq_add_neg] using (h j).2
  rw [pairRelative, complete_pair, energy, energy, ← mul_sub, ← Finset.sum_sub_distrib]
  change _ = 2 * (κ * ∑ k, F k)
  rw [he]
  unfold F
  rw [h₁, h₂]
  ring

theorem source_gap (κ : ℝ) {i : Fin n} {v : Lattice} {x y : Config n m g}
    (h : Moves (kick i v) x y) :
    κ * (Model.sq (relativeOut (sourceRelative i y) v) - Model.sq (sourceRelative i y)) =
      4 * (energy κ x - energy κ y) := by
  rw [sourceRelative, complete_source, energy, energy, ← mul_sub,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [(h i).2, kick_eq]
    ring
  · intro k _ hk
    simp [kick, hk, (h k).2]
  · simp

theorem gap_test (p : Parameters) {κ α a b w : ℝ}
    (hκ : 4 ≤ κ * p.side^2) (hα : 0 ≤ α) (hα' : α ≤ 4)
    (he : κ * a = α * b) (hw : |b| ≤ w^2) : |a| ≤ (p.side * w)^2 := by
  have hp := p.side_pos
  have hk : 0 < κ := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (_root_.sq_nonneg p.side)]
  apply (mul_le_mul_iff_right₀ hk).mp
  rw [← abs_of_pos hk, ← abs_mul, he, abs_mul, abs_of_nonneg hα, abs_of_pos hk,
    mul_pow, ← mul_assoc]
  exact mul_le_mul (hα'.trans hκ) hw (abs_nonneg _) (by positivity)

theorem pair_window (p : Parameters) {κ w : ℝ} (hκ : 4 ≤ κ * p.side^2)
    {i j : Fin n} (hij : i ≠ j) {v : Lattice} {x y : Config n m g}
    (h : Moves (kick i v - kick j v) x y) (hw : |energy κ x - energy κ y| ≤ w^2) :
    |Model.sq (relativeOut (pairRelative i j y) v) - Model.sq (pairRelative i j y)| ≤
      (p.side * w)^2 :=
  gap_test p hκ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) (pair_gap κ hij h) hw

theorem source_window (p : Parameters) {κ w : ℝ} (hκ : 4 ≤ κ * p.side^2)
    {i : Fin n} {v : Lattice} {x y : Config n m g}
    (h : Moves (kick i v) x y) (hw : |energy κ x - energy κ y| ≤ w^2) :
    |Model.sq (relativeOut (sourceRelative i y) v) - Model.sq (sourceRelative i y)| ≤
      (p.side * w)^2 :=
  gap_test p hκ (by norm_num : (0 : ℝ) ≤ 4) le_rfl (source_gap κ h) hw

end CoulombDynamics.Frame
