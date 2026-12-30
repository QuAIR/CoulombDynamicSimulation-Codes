module

public import CoulombDynamics.Partition.WindowDriver
public import CoulombDynamics.Leaf.LabelFactory

/-!
# Direct source words for a driver's supplied window table
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Leaf.LabelWindowResult

open Execution CoulombDynamics.Frame Model CoulombDynamics.Partition CoulombDynamics.Partition.ColorWord
open scoped Classical
set_option synthInstance.maxSize 2048

variable {p : Parameters} {T : ℝ} {P : Overhead}
  {n m g q b Q H w N : ℕ} {z : FinalTime.Stage} {r : ScalarSample p T b}
  {h : 0 < r.beta} {hx : 0 < leafWidth Q} {u δ : Uniform.Fraction}
  (a : LabelWindowResult P n m g q Q H (leafWidth Q) w z r h hx u δ)

def driver_labelled (room : Window.Dispatch.Costs.Room N Q (q+1) w H)
    (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Program.Labelled (P H) (a.toWindowResult.driver room hm hg).table :=
  a.labelled.compile

end CoulombDynamics.Leaf.LabelWindowResult
