module

public import CoulombDynamics.Frame.Scale

/-!
# Fixed support envelopes and explicit scales

A fixed support of size v requires at least v−1 edges. After the
vanishing prefix, the remaining homogeneous estimates form a geometric
series. The concrete choice of D uses only integer sizes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

def density (slots v : ℕ) (ξ : ℝ) := (((slots : ℝ)⁻¹)^(v - 1)) * ξ^(v - 2)

theorem density_nonneg (slots v : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) : 0 ≤ density slots v ξ := by
  unfold density
  positivity

theorem density_positive (slots v : ℕ) (hs : 0 < slots) {ξ : ℝ} (hξ : 0 < ξ) :
    0 < density slots v ξ := by
  unfold density
  positivity

/-- A common physical choice, counting shells up to a kinetic gap of
96 n m². This also covers rounded prefactors at most 32. -/
def bandsNeeded (n m : ℕ) := shellCount (96 * n * m^2)

theorem bandsNeeded_pos (n m : ℕ) : 1 ≤ bandsNeeded n m := shellCount_pos _

theorem energy_coverage {n m g : ℕ} {κ D : ℝ} (hκ : 0 ≤ κ) (hκ' : κ ≤ 32) (hD : 1 ≤ D) :
    Covers (energy κ : Config n m g → ℝ) D (bandsNeeded n m) := by
  intro x y
  apply (energy_gap_bound hκ x y).trans
  have h : (96 * (n : ℝ) * m^2) < (2 : ℝ)^(bandsNeeded n m) := by
    exact_mod_cast shellCount_covers (96 * n * m^2)
  calc
    _ ≤ 32 * (n * (3 * (m : ℝ)^2)) := mul_le_mul_of_nonneg_right hκ' (by positivity)
    _ = 96 * (n : ℝ) * m^2 := by ring
    _ ≤ _ := h.le.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD))

def chosenScale (N m J q : ℕ) : ℝ := 16384 * N * errorBase m J q

theorem chosenScale_ge {N J : ℕ} (hN : 1 ≤ N) (hJ : 1 ≤ J) (m q : ℕ) :
    1 ≤ chosenScale N m J q := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hs : (1 : ℝ) ≤ shellCount (2*m) := by
    exact_mod_cast (show 1 ≤ shellCount (2*m) from shellCount_pos _)
  have hw : 1 ≤ labelWidth q := by unfold labelWidth; simp
  unfold chosenScale errorBase degreeBase bareScale
  repeat' apply one_le_mul_of_one_le_of_one_le
  all_goals first | assumption | exact one_le_pow₀ hw | norm_num

theorem chosenScale_ratio {N J : ℕ} (hN : 1 ≤ N) (hJ : 1 ≤ J) (m q : ℕ) :
    errorRatio N m J q (chosenScale N m J q) = 1 / 16384 := by
  have hn : (0 : ℝ) < N := by positivity
  have he := errorBase_pos m hJ q
  unfold chosenScale errorRatio
  field_simp

theorem chosenScale_condition (N m J q : ℕ) :
    64 * N * degreeBase m J q ≤ chosenScale N m J q * (1 / 256) := by
  apply (mul_le_mul_of_nonneg_left (errorBase_ge m J q)
    (show (0 : ℝ) ≤ 64 * N by positivity)).trans_eq
  unfold chosenScale
  ring

theorem scale_half {N : ℕ} {D b ξ : ℝ} (hN : 1 ≤ N) (hD : 0 < D)
    (hb : 0 ≤ b) (hξ : ξ ≤ 1) (hscale : 64 * N * b ≤ D * ξ) : b / D ≤ 1 / 2 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [div_le_iff₀ hD]
  nlinarith [mul_le_mul_of_nonneg_right hn hb, mul_le_mul_of_nonneg_left hξ hD.le]

/-- Any collection of degree terms that vanishes before size v−1 has the
stated bound after summation on the support. -/
theorem support_envelope {ι : Type*} [Fintype ι] {N q : ℕ} {D b ξ c : ℝ}
    (hN : 1 ≤ N) (hD : 0 < D) (hb : 0 ≤ b) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hscale : 64 * N * b ≤ D * ξ) (hc : 0 ≤ c) (v : ℕ) (F : ℕ → Matrix ι ι ℂ)
    (hz : ∀ j < q, j < v → F j = 0)
    (hF : ∀ j < q, EntryBound (F j) (c * (b / D)^(j + 1))) :
    EntryBound (∑ j ∈ Finset.range q, F j) (c * density (2 * N) (v + 2) ξ) := by
  rcases le_total q v with h | h
  · rw [Finset.sum_eq_zero (fun j hj => hz j (Finset.mem_range.mp hj)
      ((Finset.mem_range.mp hj).trans_le h))]
    exact EntryBound.zero.mono (mul_nonneg hc (density_nonneg _ _ hξ.le))
  have hq : q = v + (q - v) := (Nat.add_sub_of_le h).symm
  have hsum : ∑ j ∈ Finset.range q, F j = ∑ i ∈ Finset.range (q - v), F (v + i) := by
    conv_lhs => rw [hq, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s := Finset.range v) (fun j hj =>
      hz j ((Finset.mem_range.mp hj).trans_le h) (Finset.mem_range.mp hj)), zero_add]
  rw [hsum]
  have he : EntryBound (∑ i ∈ Finset.range (q - v), F (v + i))
      (∑ i ∈ Finset.range (q - v), c * (b / D)^(v + 1 + i)) := by
    apply EntryBound.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show v + 1 + i = v + i + 1 by omega]
    exact hF _ (by omega)
  apply he.mono
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  have hnr : (0 : ℝ) < N := by positivity
  have hh := fixed_support_envelope hnr hD hb hξ hξ' hscale (scale_half hN hD hb hξ' hscale)
    v (q - v)
  simpa [density] using hh

end CoulombDynamics.Frame
