module

public import CoulombDynamics.Uniform.Stream.ClockAccess

/-!
# One finite-key laboratory provider for all schedules

The horizon and the number of cuts fix the accuracy of the gap keys.
The provider may be selected before the list of gaps, the answers
to the two delay queries, and the output picture.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model FinalTime.Builder Returns Returns.Streaming

variable {n m g C K : ℕ} {P : Parameters} {T ε : ℝ} {r : Overhead}

theorem uniform_readout (hs : FermionFamily g C r)
    (hi : FinalTime.Instance P n m C T ε) (hk : 1 ≤ K) :
    let L := outputLog n m T (ε/2) K
    ∃ F : Provider n m g C L r, Valid P T (ε/2/K/3) F ∧
      ∀ gaps : List ℝ, gaps.sum = T → gaps.length = K →
        ∀ pos : ∀ h ∈ gaps, 0 < h, Readout P ε hi.cutoff gaps pos F := by
  have he := hi.accuracy
  have he' := hi.tol
  have he₀ : 0 < ε/2 := by linarith
  obtain ⟨hd,hd'⟩ := per_cut hk he₀ (by linarith)
  obtain ⟨F,hF⟩ := exists_provider hs hi.electrons hi.cutoff hi.admissible
    (by linarith : 0 < ε/2/K/3) (by linarith) (outputLog_sufficient n m hi.time he₀ hk)
  refine ⟨F,hF,?_⟩
  intro gaps ht hK pos
  exact streamed_by hi.electrons hi.cutoff hi.admissible he he' gaps pos (by omega)
    (by rw [ht,hK]) (by rw [ht,hK]; exact hF)

end CoulombDynamics.Uniform.Clock
