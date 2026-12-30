module

public import CoulombDynamics.Frame.Table

/-!
# Grouping complete brackets by support

Each table has already counted the ordered collision choices at fixed
endpoints. Summation over distinct supports therefore uses a binomial
count. There is no second factor for permutations of a support.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


variable {α ι τ β : Type*} {k : ℕ} [Fintype α] [DecidableEq α]

/-- Complete homogeneous contribution on one exact label set. -/
def onSupport (F : Table α ι k) (s : Finset α) :=
  ∑ w ∈ assignments s k, F w

theorem sum_onSupport (F : Table α ι k) : ∑ s, onSupport F s = ∑ w, F w :=
  Finset.sum_fiberwise_of_maps_to (g := touched) (fun _ _ => Finset.mem_univ _) F

def supportSets (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :=
  Finset.univ.filter fun s : Finset α => s.card ≤ k + 1

@[simp] theorem mem_supportSets {s : Finset α} : s ∈ supportSets α k ↔ s.card ≤ k + 1 := by
  simp [supportSets]

theorem supportSets_count (hN : 2 ≤ Fintype.card α) (k : ℕ) :
    (supportSets α k).card ≤ 2 * Fintype.card α ^ (k + 1) := by
  have h : ∀ s ∈ supportSets α k, s.card ∈ Finset.range (k + 2) := by
    intro s hs
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact mem_supportSets.mp hs
  have he := Finset.sum_fiberwise_of_maps_to (g := Finset.card) h (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at he
  rw [← he]
  apply le_trans _ (support_count hN (k + 1))
  apply Finset.sum_le_sum
  intro j _
  have hs : ((supportSets α k).filter (fun s => s.card = j)) ⊆
      Finset.univ.powersetCard j := by
    intro s hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩
  simpa only [Finset.card_powersetCard, Finset.card_univ] using Finset.card_le_card hs

variable [Fintype τ] [DecidableEq τ] [Fintype β]
    {label : τ → α} {F : Table α (τ → β) k}
    {X : Matrix (τ → β) (τ → β) ℂ} {a : ℝ} {skew : Bool}

namespace TableLaw

theorem grouped (h : TableLaw label F X a skew) : ∑ s, onSupport F s = X :=
  (sum_onSupport F).trans h.total

theorem support (h : TableLaw label F X a skew) (s : Finset α) :
    Supported label s (onSupport F s) := by
  apply Supported.sum
  intro w hw
  have hs := (h.locality w).supported
  rwa [mem_assignments.mp hw] at hs

theorem support_parity (h : TableLaw label F X a skew) (s : Finset α) :
    (onSupport F s)ᴴ = if skew then -onSupport F s else onSupport F s := by
  cases skew <;> simp [onSupport, Matrix.conjTranspose_sum, h.parity, Finset.sum_neg_distrib]

theorem support_size (h : TableLaw label F X a skew) {s : Finset α} (hs : onSupport F s ≠ 0) :
    2 ≤ s.card ∧ s.card ≤ k + 1 := by
  obtain ⟨w, hw, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have he := (h.locality w).size hw'
  rwa [mem_assignments.mp hw] at he

theorem grouped_restrict (h : TableLaw label F X a skew) :
    ∑ s ∈ supportSets α k, onSupport F s = X := by
  apply Eq.trans _ h.grouped
  apply Finset.sum_subset (Finset.subset_univ _)
  intro s _ hs
  by_contra hn
  exact hs (mem_supportSets.mpr (h.support_size hn).2)

theorem support_bound (h : TableLaw label F X a skew) (ha : 0 ≤ a) (s : Finset α) :
    EntryBound (onSupport F s) (((s.card : ℝ)^2)^k * a) := by
  apply (EntryBound.sum_const (s := assignments s k) (Z := F) (fun w _ => h.bound w)).mono
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_assignments s k) ha

theorem support_bound_padded (h : TableLaw label F X a skew) (ha : 0 ≤ a)
    {b : ℝ} (hb : (k : ℝ) + 1 ≤ b) (s : Finset α) :
    EntryBound (onSupport F s) ((b^2)^k * a) := by
  by_cases hz : onSupport F s = 0
  · rw [hz]
    exact EntryBound.zero.mono (by positivity)
  apply (h.support_bound ha s).mono
  have hh : (s.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (h.support_size hz).2
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (Nat.cast_nonneg _) (hh.trans hb) _) _) ha

theorem norm_bound [DecidableEq β] (h : TableLaw label F X a skew) (ha : 0 ≤ a)
    (hN : 2 ≤ Fintype.card α) {b : ℝ} (hb : (k : ℝ) + 1 ≤ b) :
    ‖X‖ ≤ 2 * (Fintype.card α : ℝ)^(k + 1) * ((b^2)^k * a) := by
  rw [← h.grouped_restrict]
  apply (EntryBound.sum_const (s := supportSets α k) (Z := onSupport F)
    (fun s _ => h.support_bound_padded ha hb s)).opNorm.trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast supportSets_count hN k) (by positivity)

end TableLaw
end CoulombDynamics.Frame
