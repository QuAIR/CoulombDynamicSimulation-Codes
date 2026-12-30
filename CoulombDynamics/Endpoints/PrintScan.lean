module

public import CoulombDynamics.Endpoints.StreamScan
public import CoulombDynamics.Execution.PrintableGates

/-!
# A bit bound on the elementary rotations in direct scans
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

def PrintScan (P : Overhead) : Prop :=
  ∀ {n m g q b Q G H : ℕ} {p : Parameters} {T : ℝ} (z : Stage) (r : ScalarSample p T b)
    (h : 0 < r.beta), 1 ≤ n → 1 ≤ m → 1 ≤ g → 32 ≤ q → q ≤ G → m ≤ 2^G →
    G ≤ H → b ≤ H → Q ≤ H → n ≤ 2^H → g ≤ 2^H → r.records n ≤ 2^H →
    ∀ u δ : ℝ, Leaf.Interval (z.span r h n m q) u δ →
      δ ≤ 1 / ((r.records n : ℝ)*2^24*((G:ℝ)+2)^5) → Height H u → Height H δ →
      ∃ a : Code (Wires n (RecordWires m g) (Fin (P H))),
        Code.Printable (P H) a ∧ Nonempty (Uniform.Walk (r.records n) (P H) (P H) a) ∧
        Clean (legal n m g _) (fun _ => True) (Code.compile a)
          (ordered (Leaf.affine (generator (z.table r h n m g q)) u δ) 1) (unitError Q) ∧
        a.length ≤ r.records n * P H

theorem PrintScan.streamScan {P : Overhead} (h : PrintScan P) : StreamScan P := by
  intro n m g q b Q G H p T z r hβ hn hm hg hq hG hm' hH hb hQ hn' hg' hN u δ hi hd hu ht
  obtain ⟨a,_,ha⟩ := h z r hβ hn hm hg hq hG hm' hH hb hQ hn' hg' hN u δ hi hd hu ht
  exact ⟨a,ha⟩

end CoulombDynamics.FinalTime
