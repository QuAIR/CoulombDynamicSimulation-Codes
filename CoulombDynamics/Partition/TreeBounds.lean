module

public import CoulombDynamics.Partition.TreeError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite tree estimates

The local comparison first uses ideal children. The only term multiplied by
the number of groups is the sum of the individual local errors. The three
child replacements are each charged once for the whole packed array.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Execution Real
open scoped Matrix Matrix.Norms.L2Operator

theorem Item.length_le_width (gs : List Item) (hp : ∀ g ∈ gs, 0 < g.width) :
    gs.length ≤ (gs.map Item.width).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have h := ih fun x hx => hp x (List.mem_cons_of_mem g hx)
    have hg := hp g List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem Item.sum_error_le (gs : List Item) (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (h : ∀ g ∈ gs, ‖g.M - g.U‖ ≤ η) :
    (gs.map Item.localError).sum ≤ (gs.length : ℝ) * (2 * η) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hi := ih fun x hx => h x (List.mem_cons_of_mem g hx)
    have hg := h g List.mem_cons_self
    have hs : sqrt (3 + ‖g.M - g.U‖) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      constructor <;> linarith
    have he : g.localError ≤ 2 * η := by
      rw [Item.localError, mul_comm (2 : ℝ)]
      exact mul_le_mul hg hs (sqrt_nonneg _) hη
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

/-- Contribution of local block errors, allowing all active groups to be entangled. -/
theorem group_errors_le (gs : List Item) {N S : ℕ} {a η w : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hs : (gs.map Item.width).sum ≤ S) (hN : S ≤ 2 * N)
    (hp : ∀ g ∈ gs, 0 < g.width) (hg : ∀ g ∈ gs, Item.Valid a η w g) :
    (gs.map Item.localError).sum ≤ 4 * N * η := by
  have h := (Item.length_le_width gs hp).trans (hs.trans hN)
  have h' : (gs.length : ℝ) ≤ 2 * N := by exact_mod_cast h
  refine (Item.sum_error_le gs η hη hη' (fun g hmem => (hg g hmem).2.2.2.2.1)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right h' hη]

/-- The three uncompressed levels have no capacity error. -/
theorem full_batch_error (gs : List Item) {Q N S : ℕ} {η w : ℝ}
    (hQ : 0 < Q) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hs : (gs.map Item.width).sum ≤ S) (hN : S ≤ 2 * N)
    (hp : ∀ g ∈ gs, 0 < g.width) (hg : ∀ g ∈ gs, Item.Valid (amplitude Q) η w g) :
    ‖(Item.assemble (amplitude Q) gs).output - (Item.assemble (amplitude Q) gs).target‖ ≤
      4 * N * η := by
  obtain ⟨ha, ha'⟩ := amplitude_bounds hQ
  exact (Item.assembled_bounds gs _ _ _ ha ha'.le hg).error.trans
    (group_errors_le gs hη hη' hs hN hp hg)

/-- Local term in `eq:batch-error` after the initial three levels. -/
theorem packed_batch_error (gs : List Item) {Q N S : ℕ} {η w : ℝ}
    (hQ : 0 < Q) (hη : 0 ≤ η) (hη' : η ≤ 1 / (2 * Q)) (hw : 0 < w)
    (hratio : (Q : ℝ) ^ 3 * w ≤ S)
    (hs : (gs.map Item.width).sum ≤ S) (hN : S ≤ 2 * N)
    (hp : ∀ g ∈ gs, 0 < g.width) (hg : ∀ g ∈ gs, Item.Valid (amplitude Q) η w g) :
    ‖Item.reserved gs (amplitude Q) (slack Q) S * (Item.assemble (amplitude Q) gs).input -
      (Item.assemble (amplitude Q) gs).target‖ ≤ 4 * N * η + 6 * exp (-(Q : ℝ) / 4) := by
  obtain ⟨ha, ha'⟩ := amplitude_bounds hQ
  have hq : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hη1 : η ≤ 1 := hη'.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hd : η < slack Q := hη'.trans_lt (by
    rw [slack, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hc := (simultaneous_recovery gs S _ _ _ _ ha ha'.le hη hd hw hs hg).2
  refine hc.trans ?_
  rw [add_comm]
  exact add_le_add (group_errors_le gs hη hη1 hs hN hp hg)
    (mul_le_mul_of_nonneg_left (width_exponent hQ hw hratio hη') (by norm_num))

/-- One finite resource bound, simultaneously on the generated list, its
parallel execution schedule and the number of live slots. -/
theorem tree_resources {W : Type} [DecidableEq W] (C : TreeCode W) {Q N : ℕ} (hq : 2 ≤ Q)
    {c : ℝ} (hc : (treeDepth Q N : ℝ) ≤ c * Q) :
    let A := tree Q N
    let p := C.compile [] A
    (p.gates.length : ℝ) ≤
      (treeDepth Q N + 1 : ℝ) * (54 * exp (6 * c) * N) * C.gateRate [] A ∧
    RunsIn p.gates p.depth ∧
    (p.depth : ℝ) ≤ (3 : ℝ) ^ (1 + Real.logb (32 * Q) (2 * N)) * 3 * C.depthRate [] A ∧
    A.stackSlots ≤ (treeDepth Q N + 1) * (2 * N) := by
  let A := tree Q N
  have hvol : (A.volume : ℝ) ≤ (treeDepth Q N + 1 : ℝ) * (54 * exp (6 * c) * N) := by
    refine (Schedule.volume_le hq (treeDepth Q N) 3 (2 * N)).trans ?_
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have h := Schedule.growth_pow_le (Q := Q) (by omega) hc
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ = 54 * Schedule.growth Q ^ treeDepth Q N * N := by ring
      _ ≤ _ := by gcongr
  have hcount : (A.visits : ℝ) ≤ (3 : ℝ) ^ (1 + Real.logb (32 * Q) (2 * N)) * 3 := by
    have hu : A.visits ≤ 3 ^ (treeDepth Q N + 1) := by
      have h : 2 * A.visits + 1 ≤ 3 ^ (treeDepth Q N + 1) :=
        Schedule.visits_le Q (treeDepth Q N) 3 (2 * N)
      omega
    have hu' : (A.visits : ℝ) ≤ (3 : ℝ) ^ (treeDepth Q N + 1 : ℕ) := by exact_mod_cast hu
    refine hu'.trans ?_
    rw [pow_succ, ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (tree_depth_real Q N)) (by norm_num)
  have h := C.compile_counts [] A le_rfl le_rfl
  refine ⟨?_, (C.compile [] A).runs, ?_, Schedule.stackSlots_le _ _ _ _⟩
  · have hg := Nat.cast_le (α := ℝ) |>.mpr h.1
    rw [Nat.cast_mul] at hg
    exact hg.trans (mul_le_mul_of_nonneg_right hvol (by positivity))
  · have hd := Nat.cast_le (α := ℝ) |>.mpr h.2
    rw [Nat.cast_mul] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right hcount (by positivity))

end CoulombDynamics.Partition
