module

public import CoulombDynamics.Endpoints.Builder.Implementation

/-!
# Finite final-time certificates for the four input promises
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Builder

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Fermion Workspace.Borrow

variable {n m g k c C : ℕ} {ε T : ℝ} {p : Parameters} {r : Overhead}

theorem LabelledFamily.full (h : LabelledFamily .full g C r) (hi : Instance p n m C T ε) :
    let j := budgetLog n m T ε
    Implementation (Labelled (g:=g) (n:=n) (m:=m)) (lab p T) ε (operationError r j) (n*r j)
      (gateBound (r j) n m p T) ⌊(r j:ℝ)*budget n m p T*depthFactor C n j⌋₊ (r j) := by
  have hh := h n m p T ε hi
  simp only [Output,Mode.scans,Mode.storage,reduceCtorEq,ite_false,ite_true,Nat.cast_one,one_mul] at hh
  refine Implementation.of_count hi (hh.mono le_rfl le_rfl le_rfl (Nat.floor_mono ?_)
    le_rfl le_rfl) ?_
  · simp only [Mode.total,show Mode.full.scans n = 1 from rfl,Nat.cast_one,mul_one]
    exact mul_le_mul_of_nonneg_left (levels_bound C hi.electrons (budgetLog_min _ _ _ _))
      (mul_nonneg (by positivity) (zero_le_one.trans (budget_ge _ _ _ hi.time)))
  simpa [Mode.scans] using gate_exponent hi r le_rfl .full

theorem LabelledFamily.scan (h : LabelledFamily .scan g C r) (hi : Instance p n m C T ε) :
    let j := budgetLog n m T ε
    let G := n*gateBound (r j) n m p T
    Implementation (Labelled (g:=g) (n:=n) (m:=m)) (lab p T) ε (operationError r j) (r j)
      G ⌊G⌋₊ (r j) := by
  have hh := h n m p T ε hi
  simp only [Output,Mode.storage,Mode.scans,reduceCtorEq,ite_false,ite_true,one_mul] at hh
  exact Implementation.of_count hi (serial hh) (gate_exponent hi r le_rfl .scan)

theorem PairFamily.implemented (h : PairFamily g C c r) (hi : Instance p n m C T ε)
    (hk : n ≤ c*k) (e : Pairing n k) :
    let j := budgetLog n m T ε
    let G := gateBound (r j) n m p T
    Implementation (Paired e) (lab p T : Op n m g) ε (operationError r j) (r j) G ⌊G⌋₊ (r j) := by
  apply Implementation.of_count hi (h n m p T ε hi k hk e)
  simpa [Mode.scans] using gate_exponent hi r le_rfl .borrowed

theorem FermionFamily.implemented (h : FermionFamily g C r) (hi : Instance p n m C T ε) :
    let j := budgetLog n m T ε
    let G := gateBound (r j) n m p T
    Implementation Alternating (lab p T : Op n m g) ε (operationError r j) (r j)
      G ⌊G⌋₊ (r j) := by
  apply Implementation.of_count hi (h n m p T ε hi)
  simpa [Mode.scans] using gate_exponent hi r le_rfl .borrowed

end CoulombDynamics.FinalTime.Builder
