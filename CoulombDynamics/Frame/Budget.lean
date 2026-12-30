module

public import CoulombDynamics.Frame.Order

/-!
# Schedules for rounded Coulomb data

The small-cutoff branch uses the bare interaction picture. The
large-cutoff branch uses the two rotations and the central interaction.
All parameter decisions are made on the rounded data.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

variable {n m g b C N L q : ℕ} {p : Parameters} {T ε : ℝ}

def polyOverhead (C L q : ℕ) : ℝ :=
  let K := 2 + 3*(C : ℝ)
  let X := 1 + (L : ℝ) + q
  2 + 416 * K + (16384 * K * (2^20 * X^5))^2

theorem errorBase_poly (hn : (n : ℝ) ≤ 2^L) (hm : (m : ℝ) ≤ 2^L) (q : ℕ) :
    errorBase m (bandsNeeded n m) q ≤ 2^20 * (1 + (L : ℝ) + q)^5 := by
  let X := 1 + (L : ℝ) + q
  have hx : 0 ≤ X := by unfold X; positivity
  have hj : (bandsNeeded n m : ℝ) ≤ 8 * X := by
    have h : (bandsNeeded n m : ℝ) ≤ 8 + 3*(L:ℝ) := by exact_mod_cast bandsNeeded_budget hn hm
    unfold X
    linarith [Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) q]
  have hs : (shellCount (2*m) : ℝ) ≤ 2 * X := by
    have h : (shellCount (2*m) : ℝ) ≤ 2 + (L:ℝ) := by exact_mod_cast shellCount_budget hm
    unfold X
    linarith [Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) q]
  have hw : labelWidth q ≤ 2 * X := by
    unfold labelWidth X
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hw₀ : 0 ≤ labelWidth q := by unfold labelWidth; positivity
  have hq : (q : ℝ) + 1 ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) L]
  unfold errorBase degreeBase bareScale
  calc
    _ ≤ X * ((2 * X)^2 * (8 * (8 * X) * (576 * (2 * X)))) := by gcongr
    _ = 294912 * X^5 := by ring
    _ ≤ 2^20 * X^5 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem overhead_poly (hn : (n : ℝ) ≤ 2^L) (hm : (m : ℝ) ≤ 2^L) (q C : ℕ) :
    overhead m (bandsNeeded n m) q (2+3*(C:ℝ)) ≤ polyOverhead C L q := by
  have h := errorBase_poly hn hm q
  have hp := errorBase_pos m (bandsNeeded_pos n m) q
  simp only [overhead, polyOverhead]
  gcongr

namespace ScalarSample

variable (r : ScalarSample p T b)

def scale (n m q : ℕ) := chosenScale (r.records n) m (bandsNeeded n m) q

def schedule (q : ℕ) : Op n m g :=
  if h : 0 < r.beta then
    if (r.box h).cutoff m ≤ n then
      lowSchedule (r.box h) r.table r.kappa r.time.down
    else
      highSchedule (r.box h) r.table r.kappa (r.scale n m q) q r.time.down
  else 1

def duration (n m q : ℕ) : ℝ :=
  if h : 0 < r.beta then
    Frame.duration n (r.records n) m (bandsNeeded n m) q ((r.box h).cutoff m) r.time.down
  else 0

theorem duration_le (ha : p.Admissible n C) (hn : 1 ≤ n) (ht : 0 ≤ T)
    (hm : 1 ≤ m) (he : 0 < ε) (he' : ε ≤ 1) (q : ℕ) :
    r.duration n m q ≤ polyOverhead C (budgetLog n m T ε) q *
      (1 + T * n * min (n : ℝ) (p.cutoff m)) := by
  obtain ⟨hn', hm', _, _⟩ := scale_bounds hn hm ht he he'
  have hs := (r.records_bounds hn ha).2
  have hb : (r.records n : ℝ) ≤ (2+3*(C:ℝ)) * n := by exact_mod_cast hs
  have hΛ := cutoff_nonnegative p m
  unfold duration
  split
  next h =>
    apply (duration_bound hb (by positivity) (cutoff_nonnegative (r.box h) m)
      (r.cutoff_le h m) r.time.nonneg (r.time.le ht)).trans
    exact mul_le_mul_of_nonneg_right (overhead_poly hn' hm' _ _) (by positivity)
  next =>
    unfold polyOverhead
    positivity

theorem frame_error (ha : p.Admissible n C) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ht : 0 ≤ T) (he : 0 < ε) (he' : ε ≤ 1)
    (hq : frameOrder C (budgetLog n m T ε) ≤ q) :
    ‖(r.rounded : Op n m g) - r.schedule q‖ ≤ ε/4 := by
  obtain ⟨hn', hm', ht', he''⟩ := scale_bounds hn hm ht he he'
  obtain ⟨hN, hN'⟩ := r.records_bounds hn ha
  have hN₁ : 1 ≤ r.records n := by omega
  have hq' : 1 ≤ q := by unfold frameOrder at hq; omega
  rw [rounded, schedule]
  split
  next h =>
    split
    · rw [lowSchedule_eq _ _ _ hN₁ hm, roundedHamiltonian, sub_self, norm_zero]
      positivity
    · have hj := bandsNeeded_pos n m
      have hd := chosenScale_ge hN₁ hj m q
      have hc := energy_coverage (n := n) (m := m) (g := g) r.kappa_nonneg r.kappa_bound hd
      have hr := chosenScale_ratio hN₁ hj m q
      have h₁ := highSchedule_bound (r.box h) r.table (r.box_window h) hd hc hj hN hq'
        (hr.le.trans (by norm_num)) r.time.nonneg
      change ‖evolve (r.roundedHamiltonian h) r.time.down -
        (highSchedule (r.box h) r.table r.kappa (r.scale n m q) q r.time.down : Op n m g)‖ ≤
        r.time.down * (truncationFactor (r.records n) ((r.box h).cutoff m) (r.scale n m q) *
        (errorRatio (r.records n) m (bandsNeeded n m) q (r.scale n m q))^q) at h₁
      unfold scale at h₁
      rw [hr] at h₁
      have hΛ : (r.box h).cutoff m ≤ (2 : ℝ)^budgetLog n m T ε :=
        (div_le_self (Nat.cast_nonneg _) (r.box h).side_ge).trans hm'
      exact h₁.trans (truncation_budget hn' hm' r.time.nonneg
        ((r.time.le ht).trans (by linarith)) he he'' hΛ hN' hq)
  next =>
    rw [sub_self, norm_zero]
    positivity

theorem schedule_error (ha : p.Admissible n C) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ht : 0 ≤ T) (he : 0 < ε) (he' : ε ≤ 1)
    (hb : roundingBits C (budgetLog n m T ε) ≤ b)
    (hq : frameOrder C (budgetLog n m T ε) ≤ q) :
    ‖evolve (H p : Op n m g) T - r.schedule q‖ ≤ ε/2 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ r.rounded _).trans
  exact (add_le_add (r.rounding_error_le ha hn hm ht he he' hb)
    (r.frame_error ha hn hm ht he he' hq)).trans_eq (by ring)

end ScalarSample
end CoulombDynamics.Frame
