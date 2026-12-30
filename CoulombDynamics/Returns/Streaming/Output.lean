module

public import CoulombDynamics.Returns.Streaming.Precision

/-!
# Uniform and irregular times with a common gate precision
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

open FinalTime (Instance operationError)

variable {n m g C K : ℕ} {P : Parameters} {T ε h : ℝ} {r : Overhead}

theorem outputs (hs : FermionFamily g C r)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (b : Picture) (he : 0 < ε) (he' : ε < 1/2) (gaps : List ℝ)
    (hk : 1 ≤ gaps.length) (pos : ∀ x ∈ gaps, 0 < x) :
    let j := outputLog n m gaps.sum ε gaps.length
    let G := returnBound (overhead r j) n m gaps.length P gaps.sum
    ∃ l : Run n m g (r j), RunSpec P b ε gaps G l ∧ (∀ z ∈ l, Program.Printable (charge r j) z.gates) ∧
      Emit n gaps.length G (charge r j) l := by
  have hT : 0 ≤ gaps.sum := List.sum_nonneg (fun x hx => (pos x hx).le)
  obtain ⟨hd,hd'⟩ := per_cut hk he he'
  have hL := outputLog_sufficient n m hT he hk
  exact (pieces hs b hn hm ha hd hd' hL).join gaps pos le_rfl hn hd.le
    (by rw [mul_div_cancel₀ _ (by positivity : (gaps.length:ℝ) ≠ 0)])

theorem implementations (hs : FermionFamily g C r)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (b : Picture) (he : 0 < ε) (he' : ε < 1/2) (gaps : List ℝ)
    (hk : 1 ≤ gaps.length) (pos : ∀ x ∈ gaps, 0 < x) :
    let L := outputLog n m gaps.sum (ε/2) gaps.length
    Implements P n m g b ε (operationError (overhead r) L) gaps (r L)
      (returnBound (overhead r L) n m gaps.length P gaps.sum) (charge r L) := by
  have ht : 0 ≤ gaps.sum := List.sum_nonneg fun x hx => (pos x hx).le
  have h : Instance P n m C gaps.sum ε := ⟨ha,hn,hm,ht,he,he'⟩
  have h' := outputs hs hn hm ha b (show 0 < ε/2 by linarith) (by linarith) gaps hk pos
  refine Implements.of_count h' (by unfold operationError; positivity) ?_
  intro d hd
  have hj : budgetLog n m gaps.sum ε ≤ outputLog n m gaps.sum (ε/2) gaps.length :=
    (log_mono _ _ ht le_rfl (by positivity) (by linarith : ε/2 ≤ ε)).trans
      (by unfold outputLog; omega)
  have ha' := FinalTime.cumulative_error h hj (r:=overhead r)
    (hd.trans (output_exponent h (overhead r) gaps.length))
  linarith

theorem repeated (hs : FermionFamily g C r)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (b : Picture) (he : 0 < ε) (he' : ε < 1/2) (hk : 1 ≤ K) (hh : 0 < h) :
    let T := (K:ℝ)*h
    let j := outputLog n m T (ε/2) K
    Implements P n m g b ε (operationError (overhead r) j) (List.replicate K h) (r j)
      (returnBound (overhead r j) n m K P T) (charge r j) := by
  have hu := implementations hs hn hm ha b he he' (List.replicate K h)
    (by simpa) (by intro x hx; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx; exact hh)
  simpa only [List.length_replicate, List.sum_replicate, nsmul_eq_mul] using hu

end CoulombDynamics.Returns.Streaming
