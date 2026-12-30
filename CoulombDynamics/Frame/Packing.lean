module

public import CoulombDynamics.Frame.Address

/-!
# Slot counts and Coulomb window mass

The scale is common to the two directional preparations. It pays for
every slot, including all rejected addresses. We sum over the dyadic
shells before imposing the cutoff and boundary tests.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open CoulombDynamics.Model


/-- The sampler chooses a fixed address format on each shell, independently
of the input momentum. -/
def slotCount (r : ℕ) (B : ℝ) :=
  if B < (r : ℝ)^2 then Fintype.card (NarrowSlot r B) else Fintype.card (FullSlot r)

theorem candidate_count {r : ℕ} {u : Lattice} {B : ℝ} (hr : 0 < r) (s : Finset Lattice)
    (hs : ∀ v ∈ s, Candidate u r B v) : s.card ≤ slotCount r B := by
  rw [slotCount]
  split
  next h => exact (narrowAddresses u r B hr h).count_le s hs
  next => exact (fullAddresses u r B).count_le s hs

theorem slotCount_le {r : ℕ} {B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) :
    (slotCount r B : ℝ) ≤ 288 * min ((r : ℝ)^3) ((r : ℝ)^2 + B * r) := by
  have hr' : (0 : ℝ) < r := by positivity
  rw [slotCount]
  split
  next hn =>
    rw [narrow_card, offsetCount]
    push_cast
    have h₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h₂ := Nat.floor_le (show 0 ≤ 2 * B / r by positivity)
    have h₃ : (⌊2 * B / r⌋₊ : ℝ) ≤ 2 * r := by
      exact h₂.trans ((div_le_iff₀ hr').mpr (by nlinarith))
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 288)]
    apply le_min
    · nlinarith [mul_le_mul_of_nonneg_left (show (⌊2 * B / r⌋₊ : ℝ) + 1 ≤ 3 * r by linarith)
        (_root_.sq_nonneg (r : ℝ))]
    · have h₄ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hr').mp h₂) hr'.le
      nlinarith [mul_nonneg hB hr'.le]
  next hw =>
    rw [full_card]
    push_cast
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 288)]
    apply le_min
    · nlinarith [show 0 ≤ (r : ℝ)^3 by positivity]
    · nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt hw) hr'.le,
        show 0 ≤ (r : ℝ)^3 by positivity]

theorem padded_shell_mass (p : Parameters) {r : ℕ} {w : ℝ} (hr : 0 < r) (hw : 1 ≤ w) :
    (slotCount r ((p.side * w)^2) : ℝ) * (1 / (p.side * (r : ℝ)^2)) ≤ 576 * w := by
  have hp := p.side_pos
  have hr' : (0 : ℝ) < r := by positivity
  have hw' : 1 ≤ p.side * w := one_le_mul_of_one_le_of_one_le p.side_ge hw
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  apply (slotCount_le hr (_root_.sq_nonneg _)).trans
  rcases le_total (r : ℝ) (p.side * w) with h | h
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0 : ℝ) ≤ 288)).trans
    nlinarith [mul_le_mul_of_nonneg_right h (_root_.sq_nonneg (r : ℝ)),
      show 0 ≤ (r : ℝ)^3 by positivity]
  · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 288)).trans
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ p.side * w * r by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hw' (_root_.sq_nonneg (r : ℝ))]

theorem candidate_mass (p : Parameters) {r : ℕ} {w : ℝ} {u : Lattice} (hr : 0 < r) (hw : 1 ≤ w)
    (s : Finset Lattice) (hs : ∀ v ∈ s, Candidate u r ((p.side * w)^2) v) :
    ∑ v ∈ s, weight p v ≤ 576 * w := by
  have hp := p.side_pos
  calc
    _ ≤ ∑ _ ∈ s, 1 / (p.side * (r : ℝ)^2) :=
      Finset.sum_le_sum fun v hv => weight_le_radius p hr (hs v hv).lower
    _ ≤ (slotCount r ((p.side * w)^2) : ℝ) * (1 / (p.side * (r : ℝ)^2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (candidate_count hr s hs)) (by positivity)
    _ ≤ _ := padded_shell_mass p hr hw

/-- Shell count including the largest admissible transfer. -/
def shellCount (m : ℕ) := Nat.log 2 m + 1

theorem shellCount_pos (m : ℕ) : 0 < shellCount m := Nat.succ_pos _

theorem shellCount_covers (m : ℕ) : m < 2^shellCount m :=
  Nat.lt_pow_succ_log_self (by decide) m

theorem shell_index {ν : Lattice} {m : ℕ} (hν : ν ≠ 0) (hm : boxRadius ν ≤ m) :
    let j := Nat.log 2 (boxRadius ν)
    j < shellCount m ∧ 2^j ≤ boxRadius ν ∧ boxRadius ν < 2 * 2^j := by
  have h : boxRadius ν ≠ 0 := mt boxRadius_zero_iff.mp hν
  exact ⟨Nat.log_lt_of_lt_pow h (hm.trans_lt (shellCount_covers m)), Nat.pow_log_le_self 2 h,
    by simpa [pow_succ', mul_comm] using Nat.lt_pow_succ_log_self (b := 2) (by decide) (boxRadius ν)⟩

/-- A single energy-filtered leaf on an arbitrary subset of legal transfers. -/
theorem window_mass (p : Parameters) {w : ℝ} (hw : 1 ≤ w) (u : Lattice)
    (s : Finset Lattice) (hE : ∀ v ∈ s,
      |Model.sq (relativeOut u v) - Model.sq u| ≤ (p.side * w)^2)
    (J : ℕ) (hJ : ∀ v ∈ s, boxRadius v < 2^J) :
    ∑ v ∈ s, weight p v ≤ 576 * J * w := by
  induction J generalizing s with
  | zero =>
    rw [Finset.sum_eq_zero]
    · simp
    · intro v hv
      have h := hJ v hv
      rw [pow_zero, Nat.lt_one_iff, boxRadius_zero_iff] at h
      simp [h]
  | succ J ih =>
    rw [← Finset.sum_filter_add_sum_filter_not s (fun v => boxRadius v < 2^J)]
    have h₁ := ih (s.filter (fun v => boxRadius v < 2^J))
      (fun v hv => hE v (Finset.mem_filter.mp hv).1) (fun _ hv => (Finset.mem_filter.mp hv).2)
    have h₂ : ∑ v ∈ s.filter (fun v => ¬boxRadius v < 2^J), weight p v ≤ 576 * w := by
      apply candidate_mass p (r := 2^J) (u := u) (by positivity) hw
      intro v hv
      obtain ⟨hv, hr⟩ := Finset.mem_filter.mp hv
      exact ⟨le_of_not_gt hr, by simpa only [pow_succ'] using hJ v hv, hE v hv⟩
    apply (add_le_add h₁ h₂).trans_eq
    push_cast
    ring

end CoulombDynamics.Frame
