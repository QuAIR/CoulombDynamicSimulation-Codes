module

public import CoulombDynamics.Endpoints.Builder.Pairs
public import CoulombDynamics.Endpoints.Robust

/-!
# A common gate stream for native execution, all references and local precision
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Builder Fermion Workspace.Borrow

variable {n m g k c C w d : ℕ} {G ε δ T : ℝ} {p : Parameters} {r : Overhead}
    {S : (Config n m g → ℂ) → Prop} {A : Op n m g}

/-- A clean implementation with a fixed parallel schedule. The vector
bound extends to an arbitrary reference using `Clean.reference`. -/
def Correct (S : (Config n m g → ℂ) → Prop) (A : Op n m g) (ε : ℝ)
    (G : ℝ) (d t : ℕ) (q : DataProgram n m g w) : Prop :=
  (q.length:ℝ) ≤ G ∧ RunsIn q d ∧
    Nonempty (Uniform.Walk (volume n G) t t q) ∧
    Clean (legal n m g (Fin w)) S q A ε ∧ Native.Certified (legal n m g (Fin w)) S q A ε

/-- The same program before and after substitution of all local gates.
No catalyst, measurement or intermediate reset is used. -/
def Implementation (S : (Config n m g → ℂ) → Prop) (A : Op n m g)
    (ε δ : ℝ) (w : ℕ) (G : ℝ) (d t : ℕ) : Prop :=
  ∃ q : DataProgram n m g w, Program.Printable t q ∧
    Clean (legal n m g (Fin w)) S q A (3*ε/4) ∧ Correct S A ε G d t q ∧
    ∀ a : Approximation δ, (q.map a.gate).length = q.length ∧ Correct S A ε G d t (q.map a.gate)

theorem Correct.reference {t : ℕ} {q : DataProgram n m g w} (h : Correct S A ε G d t q)
    {R : Type*} (ψ : R → Config n m g → ℂ) (hψ : ∀ i, S (ψ i))
    (hn : HasSum (fun i => mass (ψ i)) 1) :
    Summable (fun i => mass (residual (legal n m g (Fin w)) q A (ψ i))) ∧
      (∑' i, mass (residual (legal n m g (Fin w)) q A (ψ i))) ≤ ε^2 :=
  h.2.2.2.1.reference ψ hψ hn

theorem Implementation.stable {t : ℕ} (h : Implementation S A ε δ w G d t) :
    Stable S A ε δ w G d := by
  obtain ⟨q,_,hc,⟨hg,hd,_,_,hn⟩,hh⟩ := h
  refine ⟨q,hg,hd,hc,hn,fun a => ?_⟩
  obtain ⟨hl,_,hd',_,hc',hn'⟩ := hh a
  exact ⟨hl,hd',hc',hn'⟩

theorem Implementation.of_count (hi : Instance p n m C T ε)
    (h : Scheduled S (lab p T) (3*ε/4) w G d (volume n G) (r (budgetLog n m T ε)))
    (hg : G ≤ 2^gateExponent r (budgetLog n m T ε)) :
    Implementation S (lab p T) ε (operationError r (budgetLog n m T ε)) w G d
      (r (budgetLog n m T ε)) := by
  obtain ⟨q,hq,hc,hd,hsrc,⟨x⟩⟩ := h
  have he := hi.accuracy
  have h₀ := hq.weaken (show 3*ε/4 ≤ ε by linarith)
  refine ⟨q,hsrc,hq,⟨hc,hd,⟨x⟩,h₀,h₀.certified⟩,fun a => ?_⟩
  have hh := cumulative_error (r:=r) hi le_rfl (hc.trans hg)
  have hu := (a.clean hq).weaken (show 3*ε/4 + q.length * operationError r
    (budgetLog n m T ε) ≤ ε by linarith)
  exact ⟨List.length_map _, by simpa using hc, a.depth hd, ⟨x.map a.gate⟩, hu, hu.certified⟩

end CoulombDynamics.FinalTime
