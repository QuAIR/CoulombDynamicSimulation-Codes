module

public import Mathlib
public import CoulombDynamics.Model.Physics

/-!
# Finite Coulomb shells

The integer maximum norm makes the shell size exactly 24r²+2 at radius
r > 0. The zero mode is absent. Bounds on both sides of a split use the
same physical coefficient and hold for an arbitrary finite cutoff.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open CoulombDynamics.Model


/-- Radius of a transfer in lattice units. -/
def boxRadius (v : Lattice) : ℕ := Finset.univ.sup fun k => (v k).natAbs

theorem boxRadius_le_iff {v : Lattice} {m : ℕ} :
    boxRadius v ≤ m ↔ ∀ k, -(m : ℤ) ≤ v k ∧ v k ≤ m := by
  simp only [boxRadius, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  constructor <;> intro h k <;> specialize h k <;> omega

theorem boxRadius_idx_le {m : ℕ} (v : Momentum m) : boxRadius (idx v) ≤ m :=
  boxRadius_le_iff.mpr fun k => ⟨idx_lower v k, idx_upper v k⟩

theorem natAbs_le_boxRadius (v : Lattice) (k : Fin 3) : (v k).natAbs ≤ boxRadius v :=
  Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ k)

theorem boxRadius_attained (v : Lattice) : ∃ k, (v k).natAbs = boxRadius v := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3))
    Finset.univ_nonempty (fun i => (v i).natAbs)
  exact ⟨k, hk.symm⟩

@[simp] theorem boxRadius_neg (v : Lattice) : boxRadius (-v) = boxRadius v := by
  simp [boxRadius]

@[simp] theorem boxRadius_zero : boxRadius 0 = 0 := by
  simp [boxRadius]

theorem boxRadius_zero_iff {v : Lattice} : boxRadius v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext k
    have hk := natAbs_le_boxRadius v k
    rw [h] at hk
    change v k = 0
    omega
  · rintro rfl
    exact boxRadius_zero

theorem sq_boxRadius_le (v : Lattice) : (boxRadius v : ℝ) ^ 2 ≤ Model.sq v := by
  obtain ⟨k, hk⟩ := boxRadius_attained v
  rw [← hk, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  exact Finset.single_le_sum (f := fun i => (v i : ℝ)^2) (fun _ _ => _root_.sq_nonneg _)
    (Finset.mem_univ k)

/-- Lattice cube, retaining ordinary integer addition at the boundary. -/
def cube (m : ℕ) : Finset Lattice := Finset.univ.image (@idx m)

@[simp] theorem mem_cube {m : ℕ} {v : Lattice} : v ∈ cube m ↔ boxRadius v ≤ m := by
  simp only [cube, Finset.mem_image, Finset.mem_univ, true_and, exists_idx, boxRadius_le_iff]

@[simp] theorem cube_card (m : ℕ) : (cube m).card = (2 * m + 1)^3 := by
  rw [cube, Finset.card_image_of_injective _ (idx_injective m), Finset.card_univ, card_momentum]
  rfl

theorem cube_mono {a b : ℕ} (hab : a ≤ b) : cube a ⊆ cube b :=
  fun _ h => mem_cube.mpr ((mem_cube.mp h).trans hab)

@[simp] theorem cube_zero : cube 0 = {0} := by
  ext v
  simp [boxRadius_zero_iff]

theorem sum_cube {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Lattice → α) :
    ∑ v ∈ cube m, f v = ∑ r : Momentum m, f (idx r) :=
  Finset.sum_image (idx_injective m).injOn

/-- The first shell has radius one. -/
def shell (m : ℕ) := cube (m + 1) \ cube m

@[simp] theorem mem_shell {m : ℕ} {v : Lattice} :
    v ∈ shell m ↔ boxRadius v = m + 1 := by
  simp only [shell, Finset.mem_sdiff, mem_cube]
  omega

theorem shell_card (m : ℕ) : (shell m).card = 24 * (m + 1)^2 + 2 := by
  have h := Finset.card_sdiff_add_card_eq_card (cube_mono (Nat.le_succ m))
  rw [cube_card, cube_card, ← shell] at h
  apply Nat.add_right_cancel (m := (2 * m + 1)^3)
  rw [h, Nat.succ_eq_add_one]
  ring

theorem sum_cube_succ {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Lattice → α) :
    ∑ v ∈ cube (m + 1), f v = (∑ v ∈ shell m, f v) + ∑ v ∈ cube m, f v :=
  (Finset.sum_sdiff (cube_mono (Nat.le_succ m))).symm

theorem weight_nonneg (p : Parameters) (v : Lattice) : 0 ≤ weight p v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (weight_pos p hv).le

theorem weight_le_radius (p : Parameters) {v : Lattice} {r : ℕ}
    (hr : 0 < r) (h : r ≤ boxRadius v) :
    weight p v ≤ 1 / (p.side * (r : ℝ)^2) := by
  have hv : v ≠ 0 := fun hv => by simp [hv] at h; omega
  rw [weight, ite_eq_right hv]
  have hp := p.side_pos
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_le.mpr h) 2
  apply one_div_le_one_div_of_le (by positivity)
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  exact mul_le_mul (le_mul_of_one_le_left hp.le hπ)
    (hs.trans (sq_boxRadius_le v)) (by positivity) (by positivity)

theorem shell_weight_le (p : Parameters) (m : ℕ) :
    ∑ v ∈ shell m, weight p v ≤ 26 / p.side := by
  have hp := p.side_pos
  calc
    _ ≤ ∑ _ ∈ shell m, 1 / (p.side * ((m + 1 : ℕ) : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro v hv
      exact weight_le_radius p (Nat.succ_pos m) (mem_shell.mp hv).ge
    _ = ((shell m).card : ℝ) * (1 / (p.side * ((m + 1 : ℕ) : ℝ)^2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [shell_card]
      push_cast
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem weight_cube_le (p : Parameters) (m : ℕ) :
    ∑ v ∈ cube m, weight p v ≤ 26 * m / p.side := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_cube_succ]
    apply (add_le_add (shell_weight_le p m) ih).trans_eq
    push_cast
    ring

theorem weight_sum_le (p : Parameters) (m : ℕ) :
    (∑ r : Momentum m, weight p (idx r)) ≤ 26 * m / p.side := by
  rw [← sum_cube m (weight p)]
  exact weight_cube_le p m

theorem weight_low_le (p : Parameters) (m W : ℕ) :
    (∑ r : Momentum m, if boxRadius (idx r) ≤ W then weight p (idx r) else 0) ≤
      26 * W / p.side := by
  rw [← sum_cube m (fun v => if boxRadius v ≤ W then weight p v else 0),
    ← Finset.sum_filter]
  apply le_trans _ (weight_cube_le p W)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v h => mem_cube.mpr (Finset.mem_filter.mp h).2)
    (fun v _ _ => weight_nonneg p v)

theorem shell_weight_sq_le (p : Parameters) (m : ℕ) (hm : 0 < m) :
    ∑ v ∈ shell m, weight p v ^ 2 ≤
      26 / ((m : ℝ) * p.side ^ 2) - 26 / (((m : ℝ) + 1) * p.side ^ 2) := by
  have hp := p.side_pos
  calc
    _ ≤ ∑ _ ∈ shell m, (1 / (p.side * ((m + 1 : ℕ) : ℝ)^2))^2 := by
      apply Finset.sum_le_sum
      intro v hv
      exact pow_le_pow_left₀ (weight_nonneg p v)
        (weight_le_radius p (Nat.succ_pos m) (mem_shell.mp hv).ge) _
    _ = ((shell m).card : ℝ) * (1 / (p.side * ((m + 1 : ℕ) : ℝ)^2))^2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 26 / (((m : ℝ) + 1)^2 * p.side ^ 2) := by
      rw [shell_card]
      push_cast
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    _ ≤ _ := by
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem tail_cube_le (p : Parameters) (W m : ℕ) (hW : 0 < W) (hm : W ≤ m) :
    (∑ v ∈ cube m, if W < boxRadius v then weight p v^2 else 0) ≤
      26 / ((W : ℝ) * p.side ^ 2) - 26 / ((m : ℝ) * p.side ^ 2) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact le_of_eq (Finset.sum_eq_zero fun v hv =>
      ite_eq_right (not_lt.mpr (mem_cube.mp hv)))
  | succ m hm ih =>
    rw [sum_cube_succ]
    have hs : (∑ v ∈ shell m, if W < boxRadius v then weight p v ^ 2 else 0) =
        ∑ v ∈ shell m, weight p v^2 := by
      apply Finset.sum_congr rfl
      intro v hv
      exact ite_eq_left (by rw [mem_shell.mp hv]; omega)
    rw [hs]
    apply (add_le_add (shell_weight_sq_le p m (hW.trans_le hm)) ih).trans_eq
    push_cast
    ring

theorem weight_high_sq_le (p : Parameters) (m W : ℕ) (hW : 0 < W) :
    (∑ r : Momentum m, if W < boxRadius (idx r) then weight p (idx r)^2 else 0) ≤
      26 / ((W : ℝ) * p.side ^ 2) := by
  rw [← sum_cube m (fun v => if W < boxRadius v then weight p v^2 else 0)]
  by_cases hm : W ≤ m
  · exact (tail_cube_le p W m hW hm).trans (sub_le_self _ (by positivity))
  · rw [Finset.sum_eq_zero]
    · positivity
    · exact fun v hv => ite_eq_right (not_lt.mpr ((mem_cube.mp hv).trans (le_of_not_ge hm)))

end CoulombDynamics.Frame
