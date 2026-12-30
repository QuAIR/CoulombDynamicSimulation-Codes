module

public import CoulombDynamics.Endpoints.GateBits
public import CoulombDynamics.Endpoints.Depth
public import CoulombDynamics.Endpoints.Fermions

/-!
# Robust final-time guarantees on the actual schedule
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Fermion Workspace.Borrow

variable {n m g k c C w d : ℕ} {G ε δ T : ℝ} {p : Parameters} {r : Overhead}
    {S : (Config n m g → ℂ) → Prop} {A : Op n m g}

/-- One list has a spare quarter of the error tolerance. Its native
certificate and the parallel schedule also hold for every permitted
local replacement, without changing its placement or gate count. -/
def Stable (S : (Config n m g → ℂ) → Prop) (A : Op n m g) (ε δ : ℝ)
    (w : ℕ) (G : ℝ) (d : ℕ) : Prop :=
  ∃ q : DataProgram n m g w, (q.length : ℝ) ≤ G ∧ RunsIn q d ∧
    Clean (legal n m g (Fin w)) S q A (3*ε/4) ∧
    Native.Certified (legal n m g (Fin w)) S q A ε ∧
    ∀ a : Approximation δ, (q.map a.gate).length = q.length ∧ RunsIn (q.map a.gate) d ∧
      Clean (legal n m g (Fin w)) S (q.map a.gate) A ε ∧
      Native.Certified (legal n m g (Fin w)) S (q.map a.gate) A ε

theorem Stable.execution (h : Stable S A ε δ w G d) (he : 0 ≤ ε) : AtDepth S A ε w G d := by
  obtain ⟨q,hg,hd,hc,_⟩ := h
  exact ⟨q,hc.weaken (by linarith),hg,hd⟩

theorem Stable.of_count (hi : Instance p n m C T ε)
    (h : AtDepth S (lab p T) (3*ε/4) w G d)
    (hg : G ≤ 2^gateExponent r (budgetLog n m T ε)) :
    Stable S (lab p T) ε (operationError r (budgetLog n m T ε)) w G d := by
  obtain ⟨q,hq,hc,hd⟩ := h
  have he := hi.accuracy
  refine ⟨q,hc,hd,hq,(hq.weaken (show 3*ε/4 ≤ ε by linarith)).certified,fun a => ?_⟩
  have hh := cumulative_error (r:=r) hi le_rfl (hc.trans hg)
  have hu := (a.clean hq).weaken (show 3*ε/4 + q.length * operationError r
    (budgetLog n m T ε) ≤ ε by linarith)
  exact ⟨List.length_map _, a.depth hd, hu, hu.certified⟩

theorem AllInputs.table_stable (h : AllInputs .full g C r) (hi : Instance p n m C T ε) :
    let j := budgetLog n m T ε
    Stable (Labelled (g:=g) (n:=n) (m:=m)) (lab p T) ε (operationError r j) (n*r j)
      (gateBound (r j) n m p T) ⌊(r j:ℝ)*budget n m p T*depthFactor C n j⌋₊ := by
  apply Stable.of_count hi (parallel_depth h hi)
  simpa [Mode.scans] using gate_exponent hi r le_rfl .full

theorem AllInputs.scan_stable (h : AllInputs .scan g C r) (hi : Instance p n m C T ε) :
    let j := budgetLog n m T ε
    let G := n * gateBound (r j) n m p T
    Stable (Labelled (g:=g) (n:=n) (m:=m)) (lab p T) ε (operationError r j) (r j)
      G ⌊G⌋₊ := by
  apply Stable.of_count hi (h.scan hi).depth
  exact gate_exponent hi r le_rfl .scan

theorem ManyPairs.stable (h : ManyPairs g C c r) (hi : Instance p n m C T ε)
    (hk : n ≤ c*k) (e : Pairing n k) :
    let j := budgetLog n m T ε
    let G := gateBound (r j) n m p T
    Stable (Paired e) (lab p T : Op n m g) ε (operationError r j) (r j) G ⌊G⌋₊ := by
  apply Stable.of_count hi (h n m p T ε hi k hk e).depth
  simpa [Mode.scans] using gate_exponent hi r le_rfl .borrowed

theorem WithMargin.stable (h : WithMargin g C r) (hi : Instance p n m C T ε) :
    let j := budgetLog n m T ε
    let G := gateBound (r j) n m p T
    Stable Alternating (lab p T : Op n m g) ε (operationError r j) (r j) G ⌊G⌋₊ := by
  apply Stable.of_count hi (h n m p T ε hi).depth
  simpa [Mode.scans] using gate_exponent hi r le_rfl .borrowed

end CoulombDynamics.FinalTime
