module

public import CoulombDynamics.Returns.Precision

/-!
# One local routine in either picture

For the interaction picture both free rotations are rounded from bounded
scalar answers and paid for. All three pieces act on a single physical
workspace and are concatenated without a reset.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model

open Workspace Matrix

variable {n m g C K L w : ℕ} {P : Parameters} {t h T ε δ : ℝ} {r : Overhead}

theorem free_routine (P : Parameters) (g w : ℕ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : |t| ≤ T)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hL : budgetLog n m T δ ≤ L) :
    ∃ p : DataProgram n m g w,
      Clean (legal n m g (Fin w)) (fun _ => True) p (free P t) δ ∧
      p.length = n*3*Free.axisCost m := by
  let a := Frame.DyadicSample.ofFloor (L+7) t
  let f := Frame.DyadicSample.ofFloor (L+7) (Frame.physicalPrefactor P)
  refine ⟨_,Free.rounded_clean g a f hn hm ht hd hd' (by omega),?_⟩
  rw [Code.length_compile,Free.circuit_length]

theorem lab_routine (hs : FinalTime.FermionBound g C r)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C) (hh : 0 ≤ h) (hh' : h ≤ T)
    (hd : 0 < δ) (hd' : δ < 1/2) (hL : budgetLog n m T δ ≤ L) :
    ImplementsWithin (n:=n) (m:=m) (g:=g) Alternating (lab P h) δ (r L)
      (gateBound (r L) n m P h) := by
  have hmono := r.monotone ((log_mono n m hh hh' hd le_rfl).trans hL)
  exact (hs n m hn hm P ha h δ hh hd hd').weaken hmono (gateBound_mono hmono hh)

theorem interaction_routine (hs : FinalTime.FermionBound g C r)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (ht : 0 ≤ t) (hh : 0 < h) (ht' : t+h ≤ T)
    (hd : 0 < δ) (hd' : δ < 1/2) (hL : budgetLog n m T (δ/3) ≤ L) :
    ImplementsWithin (n:=n) (m:=m) (g:=g) Alternating (step .interaction P t h) δ (r L)
      (gateBound (overhead r L) n m P h) := by
  have h₀ : 0 < δ/3 := by linarith
  have h₁ : δ/3 ≤ 1 := by linarith
  obtain ⟨a,ha',ca⟩ := free_routine P g (r L) hn hm
    (show |t| ≤ T by rw [abs_of_nonneg ht]; linarith) h₀ h₁ hL
  obtain ⟨b,hb,cb⟩ := lab_routine hs hn hm ha hh.le (by linarith) h₀ (by linarith) hL
  obtain ⟨c,hc,cc⟩ := free_routine P g (r L) hn hm
    (show |-(t+h)| ≤ T by rw [abs_neg,abs_of_nonneg (by linarith : 0 ≤ t+h)]; exact ht')
    h₀ h₁ hL
  have hin : Clean (legal n m g (Fin (r L))) Alternating a (free P t) (δ/3) :=
    ha'.restrict (fun _ _ => trivial)
  have hab := hin.append hb (free_unitary P t)
    (fun _ hx => preserves_fermions (fun π => permOp_free P π t) hx)
  have hout := hab.append hc (mul_mem (lab_unitary P h) (free_unitary P t))
    (fun _ _ => trivial)
  refine ⟨a++b++c,?_,?_⟩
  · rw [step_interaction, mul_assoc, ← show δ/3+δ/3+δ/3 = δ by ring]
    exact hout
  · rw [List.length_append, List.length_append,ca,cc]
    apply le_trans _ (gate_free_allowance r P hn hm (by linarith : 0 ≤ T)
      h₀ h₁ hL hh.le)
    push_cast
    linarith

theorem intervals (hs : FinalTime.FermionBound g C r) (b : Picture)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (hd : 0 < δ) (hd' : δ < 1/2) (hL : budgetLog n m T (δ/3) ≤ L) :
    Intervals P n m g b T δ (r L) (overhead r L) := by
  intro t h ht hh ht'
  cases b with
  | laboratory =>
    have hT : 0 ≤ T := by linarith
    have hj := (log_mono n m hT le_rfl (by positivity : 0 < δ/3) (by linarith : δ/3 ≤ δ)).trans hL
    have ho := lab_routine hs hn hm ha hh.le (by linarith) hd hd' hj
    rw [step_laboratory]
    exact ho.weaken le_rfl (gateBound_mono (overhead_dominates _ _) hh.le)
  | interaction => exact interaction_routine hs hn hm ha ht hh ht' hd hd' hL

end CoulombDynamics.Returns
