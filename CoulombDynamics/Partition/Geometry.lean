module

public import CoulombDynamics.Partition.Rates

/-!
# Width invariant for the static call tree

The parameter `w` bounds every individual group in the packed array.
The slot count `S` is common to all superposed control branches. At zero
remaining depth, and at the small-array cutoff, no positive-width group
can occur.
-/

@[expose] public section

namespace CoulombDynamics.Partition

open ColorWord

variable {Q N d warm S w S' w' b : ℕ}

structure Geometry (Q N d warm S w : ℕ) : Prop where
  size : S ≤ 2 * N
  fuel : w < (32 * Q) ^ d
  ratio : Q ^ (3 - warm) * w ≤ S

namespace Geometry

theorem root (hQ : 0 < Q) (N : ℕ) : Geometry Q N (treeDepth Q N) 3 (2 * N) (2 * N) :=
  ⟨le_rfl, tree_depth_limit hQ, by simp⟩

theorem fits (h : Geometry Q N d warm S w) (hQ : 0 < Q) : w ≤ S :=
  (Nat.le_mul_of_pos_left _ (pow_pos hQ _)).trans h.ratio

theorem zero_depth (h : Geometry Q N 0 warm S w) : w = 0 := by
  have := h.fuel
  simp at this
  exact this

theorem cutoff (h : Geometry Q N d 0 S w) (hS : S < Q ^ 3) : w = 0 := by
  have h' : Q ^ 3 * w ≤ S := h.ratio
  by_contra hw
  exact (not_lt_of_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hw)).trans h')) hS

theorem terminal (h : Geometry Q N d warm S w)
    (he : Schedule.build Q d warm S = .terminal S) : w = 0 := by
  cases d with
  | zero => exact h.zero_depth
  | succ d =>
    rw [Schedule.build] at he
    split at he
    · rename_i hx
      obtain ⟨rfl, hS⟩ := hx
      exact h.cutoff hS
    · contradiction

theorem split (h : Geometry Q N (d + 1) warm S w) (hQ : 0 < Q)
    (hw : 32 * Q * w' ≤ w) (hsmall : S' ≤ S)
    (hkeep : S ≤ Q * S') (hwarm : warm ≠ 0 → S' = S) :
    Geometry Q N d (warm - 1) S' w' := by
  refine ⟨hsmall.trans h.size, ?_, ?_⟩
  · have hl := hw.trans_lt h.fuel
    rw [pow_succ'] at hl
    exact Nat.lt_of_mul_lt_mul_left hl
  · by_cases hc : warm = 0
    · subst warm
      exact width_invariant_step hQ h.ratio hkeep hw
    rw [hwarm hc]
    have hpow : 3 - (warm - 1) ≤ 3 - warm + 1 := by omega
    calc
      _ ≤ Q ^ (3 - warm + 1) * w' :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hQ hpow)
      _ = Q ^ (3 - warm) * (Q * w') := by rw [pow_succ, mul_assoc]
      _ ≤ Q ^ (3 - warm) * w := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_assoc] at hw
        omega
      _ ≤ S := h.ratio

theorem forward (h : Geometry Q N (d + 1) warm S w) (hQ : 0 < Q)
    (hw : 32 * Q * w' ≤ w) :
    Geometry Q N d (warm - 1) (Schedule.nextF Q warm S) w' := by
  refine h.split hQ hw (Schedule.nextF_le _ _ _) ?_ ?_
  · rw [Schedule.nextF]
    split
    · exact (reserved_bounds S hQ).2.2.1
    · exact Nat.le_mul_of_pos_left _ hQ
  · intro h0
    simp [Schedule.nextF, h0]

theorem inverse (h : Geometry Q N (d + 1) warm S w) (hQ : 0 < Q)
    (hw : 32 * Q * w' ≤ w) :
    Geometry Q N d (warm - 1) (Schedule.nextI Q warm S) w' := by
  refine h.split hQ hw (Schedule.nextI_le _ _ _) ?_ ?_
  · rw [Schedule.nextI]
    split
    · exact (reserved_bounds S hQ).2.2.2
    · exact Nat.le_mul_of_pos_left _ hQ
  · intro h0
    simp [Schedule.nextI, h0]

theorem descendants (h : Geometry Q N (d + 1) warm S w) (hQ : 0 < Q) :
    Geometry Q N d (warm - 1) (Schedule.nextF Q warm S) (w / (32 * Q)) ∧
    Geometry Q N d (warm - 1) (Schedule.nextI Q warm S) (w / (32 * Q)) :=
  ⟨h.forward hQ (Nat.mul_div_le _ _), h.inverse hQ (Nat.mul_div_le _ _)⟩

theorem child_width {R : ℝ} (hQ : 0 < Q) (hs : ⌊2 * R⌋₊ ≤ w) (hb : 32 * Q ≤ b) :
    ⌊2 * (R / b)⌋₊ ≤ w / (32 * Q) := by
  rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
  exact (Nat.mul_le_mul_right _ hb).trans ((child_slots_le R b).trans hs)

theorem packed_ratio (h : Geometry Q N d 0 S w) : (Q : ℝ) ^ 3 * w ≤ S := by
  exact_mod_cast (show Q ^ 3 * w ≤ S from h.ratio)

end Geometry

end CoulombDynamics.Partition
