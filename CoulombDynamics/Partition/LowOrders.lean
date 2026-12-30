module

public import CoulombDynamics.Partition.Products

/-!
# Cancellation under the signed palette mean

A nonempty word below the excess cut vanishes after interpolation. Large
excess words are retained in the norm estimate, with their full positive
scalar mass. This is an analysis of the signed average; the circuit does
not need to identify the connected components.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Matrix Set
open scoped Matrix.Norms.L2Operator Classical BigOperators Nat

variable {I V H ι : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype ι] [DecidableEq ι]
  {B A K slots q r k P b : ℕ} {ξ β L T : ℝ}

instance colorNodeNeZero [NeZero B] [NeZero A] (j : ℕ) : NeZero (colorNode B A j) := by
  have hb := NeZero.pos B
  have ha := NeZero.pos A
  cases j <;> constructor <;> simp only [colorNode] <;> positivity

/-- Conditions used by the interpolation stage. -/
structure Palette (B A K q r : ℕ) (β : ℝ) : Prop where
  base : 2 ≤ B
  gap : 64 ≤ A
  count : 0 < K
  degree : (q - 1) / 2 + r ≤ K
  high : ∀ j : Fin K, (colorNode B A j.val : ℝ) ≤ β

theorem Palette.spacing (h : Palette B A K q r β) : 2 ≤ A := (by decide : 2 ≤ 64).trans h.gap

theorem Palette.variation (h : Palette B A K q r β) :
    ∑ j : Fin K, |weight B A K j.val| ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => |weight B A K j|)]
  refine (weight_variation h.base h.spacing h.count).trans ?_
  have ha : 64 ≤ (A : ℝ) := by exact_mod_cast h.gap
  have hd : 16 / (A : ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

def low (X : (I → Edge V) → H) (b r : ℕ) [NeZero b] :=
  ∑ e : I → Edge V with ¬r ≤ excess e univ, moment e univ true b • X e

def high (X : (I → Edge V) → H) (b r : ℕ) [NeZero b] :=
  ∑ e : I → Edge V with r ≤ excess e univ, moment e univ true b • X e

theorem split_orders (X : (I → Edge V) → H) (b r : ℕ) [NeZero b] :
    (∑ e, moment e univ true b • X e) = high X b r + low X b r :=
  (sum_filter_add_sum_filter_not _ _ _).symm

theorem norm_high (X : (I → Edge V) → H) (b r : ℕ) [NeZero b]
    (hX : ∀ e, ‖X e‖ ≤ ∏ i, envelope slots ξ (e i)) :
    ‖high X b r‖ ≤ tailMass I V slots ξ b r := by
  refine (norm_sum_le ..).trans (sum_le_sum fun e _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (moment_nonneg ..), weighted, one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left (hX e) (moment_nonneg ..)

variable [NeZero B] [NeZero A]

theorem Palette.cancel_low [Nonempty I] (p : Palette B A K q r β)
    (hk : Fintype.card I < q) (X : (I → Edge V) → H) :
    ∑ j : Fin K, weight B A K j.val • low X (colorNode B A j.val) r = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => weight B A K j • low X (colorNode B A j) r)]
  simp only [low, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_eq_zero fun e he => ?_
  have hc := ColorWord.cancel_low e univ p.base p.spacing univ_nonempty p.degree
    (by simpa using hk) (lt_of_not_ge (mem_filter.mp he).2)
  rw [← sum_smul, hc, zero_smul]

/-- A node-by-node scalar allowance after excluding small excess. -/
def largeCost (I V : Type*) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (slots : ℕ) (ξ : ℝ) (B A K r : ℕ) [NeZero B] [NeZero A] :=
  ∑ j : Fin K, |weight B A K j.val| * tailMass I V slots ξ (colorNode B A j.val) r

theorem Palette.norm_interpolated [Nonempty I] (p : Palette B A K q r β)
    (hk : Fintype.card I < q) (X : (I → Edge V) → H)
    (hX : ∀ e, ‖X e‖ ≤ ∏ i, envelope slots ξ (e i)) :
    ‖∑ j : Fin K, weight B A K j.val •
      ∑ e, moment e univ true (colorNode B A j.val) • X e‖ ≤
      largeCost I V slots ξ B A K r := by
  simp_rw [split_orders X _ r, smul_add]
  rw [sum_add_distrib, p.cancel_low hk X, add_zero]
  refine (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_high X _ r hX) (abs_nonneg _)

theorem Regime.largeCost (h : Regime slots q r ξ β L T) (p : Palette B A K q r β)
    (hs : Fintype.card V ≤ slots) (hi : Fintype.card I = k) (hk : k ≤ 2 * q) :
    largeCost I V slots ξ B A K r * (T ^ k / k !) ≤ 2 * allowance q k := by
  unfold ColorWord.largeCost
  rw [sum_mul]
  refine (sum_le_sum (g := fun j : Fin K => |weight B A K j.val| * allowance q k) ?_).trans ?_
  · intro j _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.scaled_tail hs (p.high j) hi hk) (abs_nonneg _)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right p.variation (by unfold allowance; positivity)

variable {Y : ℕ → Type*} [∀ j, Fintype (Y j)]

/-- The joint colored generator indexed by the palette and its seed. -/
def joint (K : ℕ) (C : ∀ j, Y j → V → ZMod (colorNode B A j)) (G : Table V ι)
    (s : ℝ) (w : Samples K Y) := perturb G (C w.1.val w.2) s

omit [NeZero B] [NeZero A] [DecidableEq V] [∀ j, Fintype (Y j)] in
theorem Bounded.joint_continuous {G : Table V ι} (h : Bounded slots P ξ T G)
    (K : ℕ) (C : ∀ j, Y j → V → ZMod (colorNode B A j)) :
    ContinuousOn (joint K C G) (Icc 0 T) := by
  unfold joint perturb
  refine continuousOn_pi.mpr fun w => continuousOn_finsetSum _ fun e _ => ?_
  exact (h.continuous e).const_smul (e.centered (C w.1.val w.2))

/-- Observation estimate for the nonempty ordered products. -/
theorem Palette.ordered_bound (p : Palette B A K q r β)
    {G : Table V ι} (h : Bounded slots P ξ T G)
    {C : ∀ j, Y j → V → ZMod (colorNode B A j)}
    (hC : ∀ j : Fin K, LocalLaw (C j.val) (2 * q * P))
    (hk0 : 0 < k) (hk : k < q) (t : Fin k → ℝ) (ht : ∀ i, t i ∈ Icc 0 T) :
    ‖extrapolate B A K Y _ (ordered (joint K C G) t)‖ ≤
      largeCost (Fin k) V slots ξ B A K r := by
  let := Fin.pos_iff_nonempty.mp hk0
  rw [extrapolate_apply]
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_)))
    (p.norm_interpolated (by simpa using hk) (product G t) (h.product_norm t ht))
  intro j _
  refine congrArg (weight B A K j.val • ·) ?_
  simp_rw [ordered_apply]
  change mean (Y j.val) _ (fun w => ordered (perturb G (C j.val w)) t) = _
  simp_rw [ordered_perturb]
  exact (hC j).mean_expansion (P := P)
    (Nat.mul_le_mul_right _ (by simp; omega)) _ (h.product_zero t ht)

/-- The same estimate integrated over the ordered simplex. -/
theorem Regime.term_bound (h : Regime slots q r ξ β L T) (p : Palette B A K q r β)
    (hs : Fintype.card V ≤ slots) {G : Table V ι} (hG : Bounded slots P ξ T G)
    {C : ∀ j, Y j → V → ZMod (colorNode B A j)}
    (hC : ∀ j : Fin K, LocalLaw (C j.val) (2 * q * P)) (hk0 : 0 < k) (hk : k < q) :
    ‖extrapolate B A K Y _ (term (joint K C G) k T)‖ ≤ 2 * allowance q k := by
  have hc := hG.joint_continuous K C
  refine (observed_bound (term (joint K C G)) _ h.time hc (term_continuous h.time hc)
    (fun i t ht => term_step ht.1 (hc.mono (Icc_subset_Icc_right ht.2)) i) k ?_).trans
      (h.largeCost p hs (Fintype.card_fin k) (by omega))
  intro t ht _ _
  rw [term_zero, mul_one]
  exact p.ordered_bound hG hC hk0 hk t ht

end CoulombDynamics.Partition.ColorWord
