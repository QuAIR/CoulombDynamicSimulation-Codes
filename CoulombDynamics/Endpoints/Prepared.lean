module

public import CoulombDynamics.Endpoints.Online
public import CoulombDynamics.Uniform.Startup.Observed
public import CoulombDynamics.Endpoints.Maker.InputPass

/-!
# The four final-time controllers including input sweeps
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Maker Fermion Workspace.Borrow Uniform.Clock

/-- Start with the original precision request. Two fixed passes cover
the cost of preparing and restoring the input directories, including
for a zero-time instance. The two passes are part of the gate word and
of the error allowance for independent local perturbations. -/
theorem prepared (g C c : ℕ) (hg : 1 ≤ g) :
    ∃ f s a t : Overhead, ∀ {n m : ℕ} {p : Parameters} {T ε : ℝ}
      (hi : FinalTime.Instance p n m C T ε) (q : Supply p T) (e : ∀ k, DyadicSample k ε),
      let h := halfSample e
      ∃ k, Stop (fun i => (h i).code) k ∧ k ≤ budgetLog n m T ε+4 ∧
        Startup.Produces n m 1 q h k ∧
        let L := readIndex n m q h k
        Prepared (Labelled (g:=g)) hi .full f L ∧
        Prepared (Labelled (g:=g)) hi .scan s L ∧
        (∀ l, n ≤ c*l → ∀ z : Pairing n l, Prepared (Paired z (α:=Record m g)) hi .borrowed a L) ∧
        Prepared (Alternating (ι:=Record m g)) hi .borrowed t L := by
  obtain ⟨f,s,a,t,h⟩ := online g C c hg
  refine ⟨f,s,a,t,?_⟩
  intro n m p T ε hi q e z
  obtain ⟨hi',_,hle⟩ := Preparation.half_bounds hi
  obtain ⟨j,hj,hj',h₁,h₂,h₃,h₄⟩ := h hi' q z
  exact ⟨j,hj,by omega,Startup.configureCuts hi' q z hj 1,
    h₁.prepare hi,h₂.prepare hi,fun k hk v => (h₃ k hk v).prepare hi,
    h₄.prepare hi⟩

end CoulombDynamics.FinalTime
