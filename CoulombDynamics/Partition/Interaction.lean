module

public import CoulombDynamics.Partition.Extrapolation
public import CoulombDynamics.Frame.Ordered

/-!
# Color extrapolation for exact propagators

The propagators below are the ordered exponentials of the original and
the colored generators. The perturbation used by the moment argument is
derived by differentiation, including conjugation of every matrix factor.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Matrix Set
open scoped Matrix.Norms.L2Operator Classical BigOperators

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {B A K b slots q r P : ℕ} {ξ β L T : ℝ} {G : Table V ι}

/-- Structural conditions for the physical generators. -/
structure Smooth (G : Table V ι) : Prop where
  continuous : ∀ e, Continuous (G e)
  skew : ∀ e t, (G e t)ᴴ = -G e t

def full (G : Table V ι) (t : ℝ) := ∑ e, G e t

def colored (G : Table V ι) (c : V → ZMod b) (t : ℝ) := ∑ e, e.scaled c • G e t

def path (G : Table V ι) (t : ℝ) := Frame.ordered (full G) t

def colorPath (G : Table V ι) (c : V → ZMod b) (t : ℝ) := Frame.ordered (colored G c) t

def rotated (G : Table V ι) (e : Edge V) (t : ℝ) := (path G t)ᴴ * G e t * path G t

omit [DecidableEq V] [Fintype ι] [DecidableEq ι] in
theorem Smooth.full_continuous (h : Smooth G) : Continuous (full G) :=
  continuous_finsetSum _ fun e _ => h.continuous e

omit [DecidableEq V] [Fintype ι] [DecidableEq ι] in
theorem Smooth.full_skew (h : Smooth G) (t : ℝ) : (full G t)ᴴ = -full G t := by
  simp [full, Matrix.conjTranspose_sum, h.skew, Finset.sum_neg_distrib]

omit [DecidableEq V] [Fintype ι] [DecidableEq ι] in
theorem Smooth.colored_continuous (h : Smooth G) (c : V → ZMod b) :
    Continuous (colored G c) :=
  continuous_finsetSum _ fun e _ => (h.continuous e).const_smul (e.scaled c)

omit [DecidableEq V] [Fintype ι] [DecidableEq ι] in
theorem Smooth.colored_skew (h : Smooth G) (c : V → ZMod b) (t : ℝ) :
    (colored G c t)ᴴ = -colored G c t := by
  simp [colored, Matrix.conjTranspose_sum, h.skew, Finset.sum_neg_distrib]

omit [DecidableEq V] in
theorem Smooth.path_unitary (h : Smooth G) (t : ℝ) : path G t ∈ Matrix.unitaryGroup ι ℂ :=
  Frame.ordered_unitary h.full_continuous h.full_skew t

omit [DecidableEq V] in
theorem Smooth.color_unitary (h : Smooth G) (c : V → ZMod b) (t : ℝ) :
    colorPath G c t ∈ Matrix.unitaryGroup ι ℂ :=
  Frame.ordered_unitary (h.colored_continuous c) (h.colored_skew c) t

omit [DecidableEq V] in
theorem Smooth.rotated_bound (h : Smooth G) (hG : Bounded slots P ξ T G) :
    Bounded slots P ξ T (rotated G) := by
  have hc : Continuous (path G) := Frame.ordered_continuous h.full_continuous
  constructor
  · intro e
    exact ((hc.star.mul (h.continuous e)).mul hc).continuousOn
  · intro e t ht
    have hu := h.path_unitary t
    have h1 := Frame.unitary_norm_le hu
    have h2 : ‖(path G t)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact h1
    have h3 : ‖(path G t)ᴴ * G e t‖ ≤ ‖G e t‖ :=
      (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) h2)
    exact (norm_mul_le ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h1).trans (h3.trans (hG.norm e t ht)))
  · intro e t ht he
    exact hG.size e t ht (fun hz => he (by simp [rotated, hz]))

omit [DecidableEq V] [Fintype ι] [DecidableEq ι] in
theorem subtract_full (G : Table V ι) (c : V → ZMod b) (t : ℝ) :
    colored G c t - full G t = perturb G c t := by
  simp only [colored, full, perturb, Edge.centered, sub_smul, one_smul, sum_sub_distrib]

omit [DecidableEq V] in
theorem rotated_perturb (G : Table V ι) (c : V → ZMod b) (t : ℝ) :
    perturb (rotated G) c t = (path G t)ᴴ * (colored G c t - full G t) * path G t := by
  rw [subtract_full]
  simp only [perturb, rotated, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq V] in
theorem Smooth.interaction_deriv (h : Smooth G) (c : V → ZMod b) (t : ℝ) :
    HasDerivAt (fun s => (path G s)ᴴ * colorPath G c s)
      (perturb (rotated G) c t * ((path G t)ᴴ * colorPath G c t)) t := by
  refine ((Frame.adjoint_ordered_deriv h.full_continuous h.full_skew t).mul
    (Frame.ordered_deriv (h.colored_continuous c) t)).congr_deriv ?_
  have hu : path G t * (path G t)ᴴ = 1 := (h.path_unitary t).2
  rw [rotated_perturb, Matrix.mul_assoc _ (path G t),
    ← Matrix.mul_assoc (path G t), hu, Matrix.one_mul]
  simp only [path, colorPath, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.neg_mul]
  abel

variable {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
  {C : ∀ j, Y j → V → ZMod (colorNode B A j)}

def trajectories (K : ℕ) (C : ∀ j, Y j → V → ZMod (colorNode B A j))
    (G : Table V ι) (t : ℝ) (w : Samples K Y) := colorPath G (C w.1.val w.2) t

omit [DecidableEq V] [∀ j, Fintype (Y j)] in
theorem Smooth.interaction (h : Smooth G) (hG : Bounded slots P ξ T G) (K : ℕ)
    (C : ∀ j, Y j → V → ZMod (colorNode B A j)) :
    Evolution T (joint K C (rotated G)) (fun t w => (path G t)ᴴ * trajectories K C G t w) := by
  refine ⟨(h.rotated_bound hG).joint_continuous K C, ?_, ?_, ?_⟩
  · funext w
    simp [path, trajectories, colorPath]
  · exact fun t _ w => h.interaction_deriv (C w.1.val w.2) t
  · intro t _ w
    have hu : (path G t)ᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      exact (h.path_unitary t).1
    exact mul_mem hu (h.color_unitary _ _)

theorem extrapolate_left (B A K : ℕ) (Y : ℕ → Type*) [∀ j, Fintype (Y j)]
    (M : Matrix ι ι ℂ) (W : Samples K Y → Matrix ι ι ℂ) :
    extrapolate B A K Y _ (fun w => M * W w) = M * extrapolate B A K Y _ W := by
  simp only [extrapolate_apply, mean_apply, Finset.mul_sum, Matrix.mul_smul]

variable [NeZero B] [NeZero A] [∀ j, Nonempty (Y j)]

/-- Color extrapolation in the original picture, for any locally uniform seeds. -/
theorem Regime.color_error (h : Regime slots q r ξ β L T) (p : Palette B A K q r β)
    (hs : Fintype.card V ≤ slots) (hg : Smooth G) (hG : Bounded slots P ξ T G)
    (hC : ∀ j : Fin K, LocalLaw (C j.val) (2 * q * P)) :
    ‖extrapolate B A K Y _ (trajectories K C G T) - path G T‖ ≤ 4 * (1 / 16) ^ q := by
  have he := h.perturbation p hs (hg.rotated_bound hG) hC (hg.interaction hG K C)
  rw [extrapolate_left] at he
  have hu : (path G T)ᴴ * path G T = 1 := (hg.path_unitary T).1
  have hv : ((path G T)ᴴ)ᴴ * (path G T)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact (hg.path_unitary T).2
  rw [← norm_mul_isometry (path G T)ᴴ _ hv, Matrix.mul_sub, hu]
  exact he

/-- Explicit sum of weighted mean propagators, with the total variation bound. -/
theorem Regime.color_extrapolation (h : Regime slots q r ξ β L T) (p : Palette B A K q r β)
    (hs : Fintype.card V ≤ slots) (hg : Smooth G) (hG : Bounded slots P ξ T G)
    (hC : ∀ j : Fin K, LocalLaw (C j.val) (2 * q * P)) :
    ‖(∑ j ∈ range K, weight B A K j • mean (Y j) _ (fun w => colorPath G (C j w) T)) -
      path G T‖ ≤ 4 * (1 / 16) ^ q ∧
    (∑ j ∈ range K, |weight B A K j|) ≤ 1 + 16 / (A : ℝ) := by
  rw [← extrapolate_range B A K Y (fun j w => colorPath G (C j w) T)]
  exact ⟨h.color_error p hs hg hG hC, weight_variation p.base p.spacing p.count⟩

end CoulombDynamics.Partition.ColorWord
