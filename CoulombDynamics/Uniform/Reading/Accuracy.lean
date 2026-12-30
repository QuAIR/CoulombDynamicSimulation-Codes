module

public import CoulombDynamics.Uniform.Reading.Energy
public import CoulombDynamics.Endpoints.Instance

/-!
# One finite description for a set of laboratory and interaction evolutions
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Reading

open Model CoulombDynamics.Frame

open scoped Matrix.Norms.L2Operator

variable {p : Parameters} {T ε : ℝ} {n m g C L : ℕ} {x : Reading}

structure Matches (x : Reading) (n m C L : ℕ) (p : Parameters) (T ε : ℝ) : Prop where
  legal : FinalTime.Instance p n m C T ε
  lower : budgetLog n m T ε ≤ L
  upper : L ≤ budgetLog n m T ε+3
  observed : ∃ s : Supply p T, x = capture s (digits C L)

def Possible (x : Reading) (n m C L : ℕ) :=
  ∃ p T ε, Matches x n m C L p T ε

theorem available (hi : FinalTime.Instance p n m C T ε)
    (s : Supply p T) (e : ∀ i, DyadicSample i ε) :
    ∃ j, Stop (fun i => (e i).code) j ∧ j ≤ budgetLog n m T ε+3 ∧
      let L := readIndex n m s e j
      let x := capture s (digits C L)
      Bounded n C L (digits C L) x ∧ Matches x n m C L p T ε := by
  obtain ⟨j,hj,hj'⟩ := terminating e hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  obtain ⟨hl,hu⟩ := readIndex_spec n m hi.time hi.accuracy s e hj
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl
  have ht := hi.scale.2.2.1.trans hpow
  exact ⟨j,hj,hj',bounded s _ hi.admissible (hi.scale.1.trans hpow) hi.time (by linarith),
    hi,hl,hu,s,rfl⟩

theorem Matches.room (h : Matches x n m C L p T ε) :
    16 * tolerance L ≤ ε := by
  have h₁ := h.legal.scale.2.2.2.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.lower)
  have he := h.legal.accuracy
  rw [div_le_iff₀ he] at h₁
  rw [tolerance,unitError,pow_add]
  field_simp
  linarith

theorem Matches.budget (h : Matches x n m C L p T ε) (s : Supply p T) :
    let b := roundingBits C (L+4)
    roundingBudget (rows s b n) m T b ≤ tolerance L / 4 := by
  intro b
  obtain ⟨hn,hm,ht,_⟩ := h.legal.scale
  have hw := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (h.lower.trans (show L ≤ L+4 by omega))
  have hu : 1 / tolerance L ≤ (2:ℝ)^(L+4) := by
    simp [tolerance,unitError]
  exact roundingBudget_le (hn.trans hw) (hm.trans hw) h.legal.time (ht.trans hw)
    (tolerance_pos L) hu (rows_le s b h.legal.electrons h.legal.admissible) le_rfl

theorem Matches.finalTime (h : Matches x n m C L p T ε) :
    let b := digits C L
    ‖(lab p T : Op n m g) - lab (x.model b) (x.time b)‖ ≤ tolerance L/4 := by
  obtain ⟨s,rfl⟩ := h.observed
  let b := roundingBits C (L+4)
  exact (lab_bound s b h.legal.cutoff h.legal.time le_rfl
    ((time_error s h.legal.time (b+6)).trans (mul_le_mul_of_nonneg_left
      (smaller b) (by norm_num)))).trans (h.budget s)

theorem product_close (A B D E : Op n m g)
    (ha : A ∈ Matrix.unitaryGroup _ ℂ) (he : E ∈ Matrix.unitaryGroup _ ℂ) :
    ‖A*B-D*E‖ ≤ ‖B-E‖ + ‖A-D‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub (A*B) (A*E) (D*E)).trans
  rw [← Matrix.mul_sub,← Matrix.sub_mul]
  exact add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (CStarRing.norm_le_one_of_mem_unitary ha))) ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (CStarRing.norm_le_one_of_mem_unitary he)))

theorem Matches.cut (h : Matches x n m C L p T ε)
    (mode : Picture) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ T) :
    ‖(target mode p t : Op n m g) - target mode (x.model (digits C L)) t‖ ≤
      tolerance L/2 := by
  obtain ⟨s,rfl⟩ := h.observed
  let b := roundingBits C (L+4)
  have hl : ‖(lab p t : Op n m g) - lab (nominal s b) t‖ ≤ tolerance L/4 := by
    refine (lab_bound s b h.legal.cutoff ht hu ?_).trans (h.budget s)
    rw [sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (unitError_pos b).le
  cases mode with
  | laboratory => exact hl.trans (by linarith [tolerance_pos L])
  | interaction =>
    have hf : ‖(free p (-t) : Op n m g) - free (nominal s b) (-t)‖ ≤ tolerance L/4 :=
      (free_bound s b ht hu).trans (h.budget s)
    exact (product_close _ _ _ _ (free_unitary p (-t)) (lab_unitary (nominal s b) t)).trans
      ((add_le_add hl hf).trans_eq (by ring))

end CoulombDynamics.Uniform.Reading
