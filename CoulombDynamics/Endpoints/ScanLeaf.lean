module

public import CoulombDynamics.Endpoints.Stage
public import CoulombDynamics.Leaf.Affine
public import CoulombDynamics.Execution.Polynomial
public import CoulombDynamics.Execution.Code

/-!
# Interface for one direct-scan call
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

/-- The size parameter G controls normalization. H also includes all words
used for segment endpoints. Keeping them separate avoids a dependence of
the time step on its own encoding length. -/
def ScanLeaf (P : Overhead) : Prop :=
  ∀ {n m g q b Q G H : ℕ} {p : Parameters} {T : ℝ} (z : Stage) (r : ScalarSample p T b)
    (h : 0 < r.beta), 1 ≤ n → 1 ≤ m → 1 ≤ g → 32 ≤ q → q ≤ G → m ≤ 2^G →
    G ≤ H → b ≤ H → Q ≤ H → n ≤ 2^H → g ≤ 2^H → r.records n ≤ 2^H →
    ∀ u δ : ℝ, Leaf.Interval (z.span r h n m q) u δ →
      δ ≤ 1 / ((r.records n : ℝ)*2^24*((G:ℝ)+2)^5) → Height H u → Height H δ →
      ∃ a : Code (Wires n (RecordWires m g) (Fin (P H))),
        Clean (legal n m g _) (fun _ => True) (Code.compile a)
          (ordered (Leaf.affine (generator (z.table r h n m g q)) u δ) 1) (unitError Q) ∧
        a.length ≤ r.records n * P H

end CoulombDynamics.FinalTime
