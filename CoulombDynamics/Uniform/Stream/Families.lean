module

public import CoulombDynamics.Uniform.Stream.FinalTime

/-!
# Final-time family instances with dispatch and space guarantees
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Builder

open Model Execution Fermion Workspace.Borrow

variable {n m g C c k : ℕ} {p : Parameters} {T ε : ℝ} {r : Overhead}

theorem LabelledFamily.full_stream (h : LabelledFamily .full g C r)
    (hi : Instance p n m C T ε) :
    let L := budgetLog n m T ε
    StreamImplementation (Labelled (g:=g) (n:=n) (m:=m)) (lab p T)
      ε (operationError r L) (n*r L) .full p T r L
      ⌊(r L:ℝ)*budget n m p T*depthFactor C n L⌋₊ := by
  refine Implementation.streamed ?_ hi le_rfl
  simpa [Mode.scans] using h.full hi

theorem LabelledFamily.scan_stream (h : LabelledFamily .scan g C r)
    (hi : Instance p n m C T ε) :
    let L := budgetLog n m T ε
    StreamImplementation (Labelled (g:=g) (n:=n) (m:=m)) (lab p T)
      ε (operationError r L) (r L) .scan p T r L
      ⌊n*gateBound (r L) n m p T⌋₊ := by
  refine Implementation.streamed ?_ hi le_rfl
  simpa [Mode.scans] using h.scan hi

theorem FermionFamily.stream (h : FermionFamily g C r) (hi : Instance p n m C T ε) :
    let L := budgetLog n m T ε
    StreamImplementation Alternating (lab p T : Op n m g)
      ε (operationError r L) (r L) .borrowed p T r L
      ⌊gateBound (r L) n m p T⌋₊ := by
  refine Implementation.streamed ?_ hi le_rfl
  simpa [Mode.scans] using h.implemented hi

theorem PairFamily.stream (h : PairFamily g C c r) (hi : Instance p n m C T ε)
    (hk : n ≤ c*k) (e : Pairing n k) :
    let L := budgetLog n m T ε
    StreamImplementation (Paired e) (lab p T : Op n m g)
      ε (operationError r L) (r L) .borrowed p T r L
      ⌊gateBound (r L) n m p T⌋₊ := by
  refine Implementation.streamed ?_ hi le_rfl
  simpa [Mode.scans] using h.implemented hi hk e

end CoulombDynamics.FinalTime.Builder
