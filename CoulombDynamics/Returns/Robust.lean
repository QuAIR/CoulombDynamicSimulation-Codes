module

public import CoulombDynamics.Returns.Replacement
public import CoulombDynamics.Returns.Upper
public import CoulombDynamics.Endpoints.GateBits

/-!
# Uniform gate precision at every prescribed output
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model

open FinalTime (Instance operationError gateExponent)

variable {n m g C K : ℕ} {P : Parameters} {T ε : ℝ} {r : Overhead}

/-- The more accurate call used below costs at most one extra bit
beyond the output precision. -/
theorem outputLog_half (n m K : ℕ) (T ε : ℝ) :
    outputLog n m T (ε/2) K ≤ outputLog n m T ε K + 1 := by
  have hj : budgetLog n m T (ε/2) ≤ budgetLog n m T ε+1 := by
    refine budgetLog_le.mpr ⟨(budgetLog_min n m T ε).trans (by omega),?_⟩
    rw [pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right (logSize_bound n m T ε) (by norm_num : (0:ℝ) ≤ 2))
    unfold logSize
    rw [div_div_eq_mul_div]
    ring_nf
    linarith
  unfold outputLog
  omega

theorem output_exponent (h : Instance P n m C T ε) (r : Overhead) (K : ℕ) :
    let L := outputLog n m T (ε/2) K
    returnBound (r L) n m K P T ≤ 2^gateExponent r L := by
  have ht := h.time
  have he := h.accuracy
  have hj : budgetLog n m T ε ≤ outputLog n m T (ε/2) K :=
    (log_mono _ _ ht le_rfl (by positivity) (by linarith : ε/2 ≤ ε)).trans
      (by unfold outputLog; omega)
  have hk : (K:ℝ) ≤ 2^outputLog n m T (ε/2) K :=
    (show (K:ℝ) ≤ 2^Nat.clog 2 K by exact_mod_cast Nat.le_pow_clog (b:=2) (by decide) K).trans
      (pow_le_pow_right₀ (by norm_num) (by unfold outputLog; omega))
  have hv := rate_nonneg n m P
  refine le_trans ?_ (FinalTime.return_exponent h r hj hk)
  exact le_mul_of_one_le_left (by unfold returnBound; positivity) (by exact_mod_cast h.electrons)

theorem stable_outputs (hs : FinalTime.FermionBound g C r)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (b : Picture) (he : 0 < ε) (he' : ε < 1/2) (gaps : List ℝ)
    (hk : 1 ≤ gaps.length) (pos : ∀ x ∈ gaps, 0 < x) :
    let L := outputLog n m gaps.sum (ε/2) gaps.length
    Stable P n m g b ε (operationError (overhead r) L) gaps (r L)
      (returnBound (overhead r L) n m gaps.length P gaps.sum) := by
  have ht : 0 ≤ gaps.sum := List.sum_nonneg fun x hx => (pos x hx).le
  have h : Instance P n m C gaps.sum ε := ⟨ha,hn,hm,ht,he,he'⟩
  have h' := upper_from_final hs hn hm ha b (show 0 < ε/2 by linarith) (by linarith) gaps hk pos
  refine h'.stable (by unfold operationError; positivity) ?_
  intro d hd
  have hj : budgetLog n m gaps.sum ε ≤ outputLog n m gaps.sum (ε/2) gaps.length :=
    (log_mono _ _ ht le_rfl (by positivity) (by linarith : ε/2 ≤ ε)).trans
      (by unfold outputLog; omega)
  have ha' := FinalTime.cumulative_error h hj (r:=overhead r)
    (hd.trans (output_exponent h (overhead r) gaps.length))
  linarith

end CoulombDynamics.Returns
