module

public import CoulombDynamics.Partition.Rejection
public import CoulombDynamics.Partition.SeedWidth

/-!
# The actual mean block at one partition node

All interpolation branches use the same polynomial coefficients. The seed
comparison is applied to the capped action, separately at each palette.
After this step the signed combination acts on the true propagators, with
no probability of rejection or discretization left as a premise.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Finset Real ColorWord
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {B A K q r b β Q P slots M : ℕ} {R ξ T : ℝ}

theorem ColorWord.Palette.combination_error (p : Palette B A K q r β)
    (X Y : Fin K → H) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ j, ‖X j - Y j‖ ≤ ε) :
    ‖(∑ j : Fin K, weight B A K j.val • X j) -
      ∑ j : Fin K, weight B A K j.val • Y j‖ ≤ 2 * ε := by
  rw [← sum_sub_distrib]
  simp_rw [← smul_sub]
  refine (norm_sum_le ..).trans ((sum_le_sum
    (g := fun j : Fin K => |weight B A K j.val| * ε) ?_).trans ?_)
  · intro j _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right p.variation hε

def nodeAllowance (Q β : ℕ) : ℝ :=
  4 * (1 / 16) ^ Q + 2 * (2 / 2 ^ (2 * Q) + 4 * β * Load.rate ^ Q)

theorem nodeAllowance_nonneg (Q β : ℕ) : 0 ≤ nodeAllowance Q β := by
  have := Load.rate_pos
  unfold nodeAllowance
  positivity

variable {V ι F : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [NeZero B] [NeZero A] {G : Table V ι}

/-- Common-seed, integer-rounded trajectory, including the load test. -/
def branch (Q P b : ℕ) [NeZero b] (bits : F ≃ Fin M) (z : V → F)
    (R T : ℝ) (G : Table V ι) (a : Fin (2 * Q * P) → F) :=
  Load.capped Q (R / b) G T (Seed.actual b bits z a)

def nodeMatrix (B A K Q P : ℕ) [NeZero B] [NeZero A] (bits : F ≃ Fin M) (z : V → F)
    (R T : ℝ) (G : Table V ι) :=
  ∑ j : Fin K, weight B A K j.val •
    mean (Fin (2 * Q * P) → F) _ (branch Q P (colorNode B A j.val) bits z R T G)

omit [NeZero B] [NeZero A] [Fintype F] [DecidableEq V] in
theorem branch_unitary (Q P b : ℕ) [NeZero b] (bits : F ≃ Fin M) (z : V → F)
    (R T : ℝ) (hg : Smooth G) (a : Fin (2 * Q * P) → F) :
    branch Q P b bits z R T G a ∈ Matrix.unitaryGroup ι ℂ :=
  Load.capped_unitary hg _ _ _ _

omit [NeZero B] [NeZero A] [Fintype F] in
theorem child_scale (hQ : 0 < Q) (hb : 0 < b) (hb' : b ≤ β)
    (hR : 64 * Q * β ≤ R) : 64 * Q ≤ R / b := by
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb') (by positivity)).trans hR

omit [NeZero B] [NeZero A] in
theorem branch_error [NeZero b] [NeZero M] (bits : F ≃ Fin M) {z : V → F}
    (hz : Function.Injective z) (hg : Smooth G) (hQ : 0 < Q) (hP : 1 ≤ P)
    (hb : 64 ≤ b) (hb' : b ≤ β) (hR : 64 * Q * β ≤ R)
    (hv : Fintype.card V ≤ Load.cap Q R) (T : ℝ)
    (hs : Fintype.card V ≤ slots) (hw : Seed.requirement slots β Q ≤ M) :
    ‖mean (Fin (2 * Q * P) → F) _ (branch Q P b bits z R T G) -
      mean ((Fin (2 * Q * P) → F) × (V → Fin b)) _
        (fun u => colorPath G (Seed.ideal b bits z u) T)‖ ≤
      2 / 2 ^ (2 * Q) + 4 * β * Load.rate ^ Q := by
  have hv' : Fintype.card V ≤ Load.cap Q (b * (R / b)) := by
    rw [mul_div_cancel₀ _ (by positivity : (b : ℝ) ≠ 0)]
    exact hv
  refine (Load.actual_error bits hz hg hQ (Nat.le_mul_of_pos_right _ hP) hb
    (child_scale hQ (NeZero.pos b) hb' hR) hv' T hs hb' hw).trans ?_
  have := Load.rate_pos
  gcongr

/-- The true mean block error, uniform over the accepted parent layout. -/
theorem node_error [NeZero M] (p : Palette B A K Q r β) (hB : 64 ≤ B)
    (bits : F ≃ Fin M) {z : V → F} (hz : Function.Injective z)
    (hg : Smooth G) (hG : Bounded slots P ξ T G) (hP : 1 ≤ P)
    (h : Regime slots Q r ξ β 16 T)
    (hR : 64 * Q * β ≤ R) (hv : Fintype.card V ≤ Load.cap Q R)
    (hs : Fintype.card V ≤ slots) (hw : Seed.requirement slots β Q ≤ M) :
    ‖nodeMatrix B A K Q P bits z R T G - path G T‖ ≤ nodeAllowance Q β := by
  let Y (j : ℕ) := (Fin (2 * Q * P) → F) × (V → Fin (colorNode B A j))
  let C := fun j => (Seed.ideal (k := 2 * Q * P) (colorNode B A j) bits z)
  have hk : 0 < 2 * Q * P := Nat.mul_pos (Nat.mul_pos (by decide) h.positive) hP
  have he := h.color_error (Y := Y) (C := C) p hs hg hG
    (fun j => Seed.ideal_law bits hz hk _)
  rw [extrapolate_apply] at he
  simp only [Y, C, trajectories] at he
  have hβ (j : Fin K) : colorNode B A j.val ≤ β := Nat.cast_le.mp (p.high j)
  have hcmp (j : Fin K) := branch_error bits hz hg h.positive hP
    (hB.trans (base_le p.base p.spacing j.val)) (hβ j) hR hv T hs hw
  have hh := Load.rate_pos
  have hc := p.combination_error _ _ (by positivity) hcmp
  have ht := (norm_add_le ..).trans (add_le_add hc he)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans_eq (add_comm _ _)

/-- Width and parent-load invariants reduce to the single stopping condition. -/
theorem internal_width (hQ : 4 ≤ Q) (hR : 64 * Q * maxColors Q ≤ R) :
    64 * Q * maxColors Q ≤ ⌊2 * R⌋₊ ∧ 64 * (Q : ℝ) ≤ R := by
  have hb := maxColors_ge hQ
  have h1 : (1 : ℝ) ≤ maxColors Q := by
    exact_mod_cast (show 1 ≤ maxColors Q by omega)
  have h2 : 64 * (Q : ℝ) ≤ R :=
    (le_mul_of_one_le_right (by positivity) h1).trans hR
  have h3 : 0 ≤ R := le_trans (by positivity) h2
  refine ⟨Nat.le_floor ?_, h2⟩
  push_cast
  linarith

/-- The internal-node instance with exact physical width and the recursive palette. -/
theorem inner_node_error [NeZero Q] [NeZero M] (bits : F ≃ Fin M)
    {z : V → F} (hz : Function.Injective z)
    (hg : Smooth G) (hG : Bounded ⌊2 * R⌋₊ P ξ T G) (hP : 1 ≤ P)
    (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hT : 0 ≤ T) (ht : T ≤ step Q)
    (hR : 64 * Q * maxColors Q ≤ R) (hv : Fintype.card V ≤ Load.cap Q R)
    (hw : Seed.requirement ⌊2 * R⌋₊ (maxColors Q) Q ≤ M) :
    ‖nodeMatrix (32 * Q) (64 * Q) (innerCount Q) Q P bits z R T G - path G T‖ ≤
      nodeAllowance Q (maxColors Q) := by
  obtain ⟨h1, h2⟩ := internal_width hQ hR
  exact node_error (inner_palette hQ) (by omega) bits hz hg hG hP
    (inner_regime hQ h1 hξ hξ' hT ht) hR hv (Load.cap_fits h2 hv) hw

end CoulombDynamics.Partition
