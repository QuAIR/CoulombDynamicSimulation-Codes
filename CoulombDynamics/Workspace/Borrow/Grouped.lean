module

public import CoulombDynamics.Workspace.Borrow.Covariance
public import CoulombDynamics.Workspace.Borrow.Allowance
public import CoulombDynamics.Partition.ColorTheorem

/-!
# Grouping all terms by their packed images

The table has all nonempty packed supports, including singletons arising
from the interaction of two members of one pair. Its generator uses the
new clock at every time, including for time-dependent terms.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow.Packing

open Matrix Finset
open scoped Matrix.Norms.L2Operator
open CoulombDynamics.Model (Config Op)
open CoulombDynamics.Frame (Label GeneratorTable Dense recordCount Supported)
open CoulombDynamics.Partition (Edge)
open CoulombDynamics.Partition.ColorWord (Table Smooth Bounded full nonemptyTable)

variable {n m g q : ℕ} {σ B : Type*} [Fintype σ] [DecidableEq B]
  (P : Packing (Label n σ) B) {F : GeneratorTable n m g σ} {ξ T : ℝ}

def grouped (F : GeneratorTable n m g σ) (s : Finset B) (t : ℝ) : Op n m g :=
  (1/32 : ℝ) • ∑ e ∈ P.fiber s, F e (t/32)

def table (F : GeneratorTable n m g σ) : Table B (Config n m g) :=
  nonemptyTable (P.grouped F)

theorem empty_zero (h : Dense (2 * recordCount n σ) q ξ T F) (t : ℝ) :
    P.grouped F ∅ t = 0 := by
  unfold grouped
  refine Eq.trans (congrArg _ (Finset.sum_eq_zero fun e he => ?_)) (smul_zero _)
  by_contra hn
  have hs := (h.size e _ hn).1
  have he' := P.mem_fiber.mp he
  rw [Finset.image_eq_empty] at he'
  simp [he'] at hs

theorem table_smooth (h : Dense (2 * recordCount n σ) q ξ T F) : Smooth (P.table F) where
  continuous s := by
    unfold table nonemptyTable grouped
    exact Continuous.const_smul (continuous_finsetSum _ fun e _ =>
      (h.continuous e).comp (continuous_id.div_const (32:ℝ))) (1/32:ℝ)
  skew s t := by
    simp [table, nonemptyTable, grouped, Matrix.conjTranspose_sum, h.skew,
      Finset.sum_neg_distrib]

theorem table_supported (h : Dense (2 * recordCount n σ) q ξ T F) (s : Edge B) (t : ℝ) :
    Supported (P.label ∘ Frame.site σ) s.val (P.table F s t) := by
  have h₁ : Supported (P.label ∘ Frame.site σ) s.val
      (∑ e ∈ P.fiber s.val, F e (t/32)) := by
    refine Supported.sum (fun e he => ?_)
    have hm (i : Fin n) (hi : Frame.site σ i ∈ e) :
        (P.label ∘ Frame.site σ) i ∈ s.val := by
      rw [← P.mem_fiber.mp he]
      exact mem_image_of_mem _ hi
    exact ⟨fun hn i hi => (h.supported _ _).spectator hn i (mt (hm i) hi),
      fun π hπ => (h.supported _ _).invariant π (fun i hi => hπ i (hm i hi))⟩
  exact ⟨fun hn i hi => h₁.spectator (fun hz => hn (by
      simp [table, nonemptyTable, grouped, hz])) i hi,
    fun π hπ x y => by simp only [table, nonemptyTable, grouped, Matrix.smul_apply,
      h₁.invariant π hπ x y]⟩

theorem table_commute (h : Dense (2 * recordCount n σ) q ξ T F)
    (s r : Edge B) (hd : Disjoint s.val r.val) (t u : ℝ) :
    Commute (P.table F s t) (P.table F r u) :=
  (P.table_supported h s t).commute (P.table_supported h r u) hd

theorem table_size (h : Dense (2 * recordCount n σ) q ξ T F)
    (s : Edge B) (t : ℝ) (hn : P.table F s t ≠ 0) : s.val.card ≤ q+1 := by
  have hs : ∑ e ∈ P.fiber s.val, F e (t/32) ≠ 0 :=
    fun he => hn (by simp [table, nonemptyTable, grouped, he])
  obtain ⟨e,he,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact (P.fiber_card_le he).trans (h.size e _ hn).2

variable [Fintype B]

theorem table_bound (h : Dense (2 * recordCount n σ) q (ξ/16) T F)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (s : Edge B) {t : ℝ} (ht : t ∈ Set.Icc 0 (32*T)) :
    ‖P.table F s t‖ ≤ allowance (4 * Fintype.card B) s.val.card ξ := by
  have hb : 1 ≤ Fintype.card B := Fintype.card_pos_iff.mpr ⟨s.anchor⟩
  have hc : Fintype.card B ≤ recordCount n σ := P.count
  have hN : 1 ≤ 2 * recordCount n σ := by omega
  let a := allowance (2*recordCount n σ) s.val.card (ξ/16)
  have hξ₀ : 0 ≤ ξ/16 := by positivity
  have ha : 0 ≤ a := allowance_nonneg _ _ hξ₀
  have hF (e : Finset (Label n σ)) (he : e ∈ P.fiber s.val) : ‖F e (t/32)‖ ≤ a := by
    by_cases hn : F e (t/32) = 0
    · rwa [hn, norm_zero]
    have ht' : t/32 ∈ Set.Icc 0 T := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact (h.norm (h.size _ _ hn).1 ht').trans
      (allowance_mono hN hξ₀ (by linarith) (P.fiber_card_le he))
  have hes := Finset.sum_le_sum hF
  rw [Finset.sum_const,nsmul_eq_mul] at hes
  unfold table nonemptyTable grouped
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/32)]
  have hs : ((P.fiber s.val).card : ℝ) ≤ 3^s.val.card := by exact_mod_cast P.fiber_bound s.val
  refine le_trans ?_ (allowance_packed hb hc hξ (Finset.card_pos.mpr s.property))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (((norm_sum_le _ _).trans hes).trans (mul_le_mul_of_nonneg_right hs ha)) (by norm_num)

theorem table_bounded (h : Dense (2 * recordCount n σ) q (ξ/16) T F)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    Bounded (4 * Fintype.card B) (q+1) ξ (32*T) (P.table F) where
  continuous s := ((P.table_smooth h).continuous s).continuousOn
  norm s _ ht := P.table_bound h hξ hξ' s ht
  size s t _ := P.table_size h s t

theorem table_full (h : Dense (2 * recordCount n σ) q ξ T F) (t : ℝ) :
    full (P.table F) t = (1/32 : ℝ) • ∑ e, F e (t/32) := by
  rw [table, Partition.ColorWord.full_nonempty _ (P.empty_zero h)]
  unfold grouped
  rw [← Finset.smul_sum]
  exact congrArg _ (sum_fiberwise_of_maps_to (g := fun e => e.image P.label)
    (fun _ _ => mem_univ _) (fun e => F e (t/32)))

end CoulombDynamics.Workspace.Borrow.Packing
