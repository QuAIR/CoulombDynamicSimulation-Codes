module

public import CoulombDynamics.Returns.Streaming.Single

/-!
# One charged stream for each interval in either picture
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

open Workspace

variable {n m g C L : ℕ} {P : Parameters} {t h T δ : ℝ} {r : Overhead}

def charge (r : Overhead) : Overhead := 3*overhead r + 20 + (4*Overhead.input+25)

theorem charge_eq (r : Overhead) (L : ℕ) : charge r L = 3*overhead r L+20+(4*L+25) := rfl

theorem interaction_routine (hs : FermionFamily g C r)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (ht : 0 ≤ t) (hh : 0 < h) (ht' : t+h ≤ T)
    (hd : 0 < δ) (hd' : δ < 1/2) (hL : budgetLog n m T (δ/3) ≤ L) :
    Chunk (n:=n) (m:=m) (g:=g) Alternating (step .interaction P t h) δ (r L)
      (gateBound (overhead r L) n m P h) (charge r L) := by
  have h₀ : 0 < δ/3 := by linarith
  have h₁ : δ/3 ≤ 1 := by linarith
  obtain ⟨a,ha',ca,sa,⟨xa⟩⟩ := free_call P g (r L) hn hm
    (show |t| ≤ T by rw [abs_of_nonneg ht]; linarith) h₀ h₁ hL (Uniform.witness _ _)
  obtain ⟨b,hb,cb,sb,⟨xb⟩⟩ := laboratory hs hn hm ha hh.le (by linarith) h₀ (by linarith) hL
  obtain ⟨c,hc,cc,sc,⟨xc⟩⟩ := free_call P g (r L) hn hm
    (show |-(t+h)| ≤ T by rw [abs_neg,abs_of_nonneg (by linarith : 0 ≤ t+h)]; exact ht')
    h₀ h₁ hL (Uniform.witness _ _)
  have hin : Clean (legal n m g (Fin (r L))) Alternating a (free P t) (δ/3) :=
    ha'.restrict (fun _ _ => trivial)
  have hab := hin.append hb (free_unitary P t)
    (fun _ hx => preserves_fermions (fun π => permOp_free P π t) hx)
  have hout := hab.append hc (mul_mem (lab_unitary P h) (free_unitary P t))
    (fun _ _ => trivial)
  have hfree := Free.axisCost_le hn hm (by linarith : 0 ≤ T) h₀ h₁ hL
  have hc₁ : 4*Free.axisCost m+(4*L+25) ≤ charge r L := by
    rw [charge_eq,overhead_apply]
    omega
  have hc₂ : r L ≤ charge r L := by rw [charge_eq,overhead_apply]; omega
  refine ⟨a++b++c,?_,?_,((sa.mono hc₁).append (sb.mono hc₂)).append (sc.mono hc₁),⟨?_⟩⟩
  · rw [step_interaction, mul_assoc, ← show δ/3+δ/3+δ/3 = δ by ring]
    exact hout
  · rw [List.length_append, List.length_append,ca,cc]
    apply le_trans _ (gate_free_allowance r P hn hm (by linarith : 0 ≤ T)
      h₀ h₁ hL hh.le)
    push_cast
    linarith

  have hv := volume_mono n
    (gateBound_mono (n:=n) (m:=m) (P:=P) (overhead_dominates r L) hh.le)
  have hv' : n ≤ volume n (gateBound (overhead r L) n m P h) := Nat.le_add_right _ _
  let x := xa.mono hv' le_rfl le_rfl
  let y := xb.mono hv le_rfl le_rfl
  let z := xc.mono hv' le_rfl le_rfl
  refine ((x.append y).append z).mono le_rfl ?_ ?_ <;>
    rw [charge_eq,overhead_apply] <;> unfold freeWork <;> omega

def Pieces (P : Parameters) (n m g : ℕ) (b : Picture) (T δ : ℝ) (w a c : ℕ) : Prop :=
  ∀ t h : ℝ, 0 ≤ t → 0 < h → t+h ≤ T →
    Chunk Alternating (step b P t h : Op n m g) δ w (gateBound a n m P h) c

theorem pieces (hs : FermionFamily g C r) (b : Picture)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (hd : 0 < δ) (hd' : δ < 1/2) (hL : budgetLog n m T (δ/3) ≤ L) :
    Pieces P n m g b T δ (r L) (overhead r L) (charge r L) := by
  intro t h ht hh ht'
  cases b with
  | laboratory =>
    have hT : 0 ≤ T := by linarith
    have hj := (log_mono n m hT le_rfl (by positivity : 0 < δ/3) (by linarith : δ/3 ≤ δ)).trans hL
    have ho := laboratory hs hn hm ha hh.le (by linarith) hd hd' hj
    rw [step_laboratory]
    exact ho.mono (gateBound_mono (overhead_dominates _ _) hh.le)
      (by rw [charge_eq,overhead_apply]; omega)
  | interaction => exact interaction_routine hs hn hm ha ht hh ht' hd hd' hL

end CoulombDynamics.Returns.Streaming
