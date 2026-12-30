module

public import CoulombDynamics.Leaf.LabelFactory

/-!
# Single-request costs for both labelled interfaces

The controller issues at most one tagged instruction per request.
A request in either direction descends through one branch at each
level and inspects at most one bounded local list.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Uniform
open CoulombDynamics.Model CoulombDynamics.Frame
open CoulombDynamics.Uniform.Stream.Cursor

variable {p : Parameters} {T : ℝ} {b : ℕ}
variable {P : Overhead} {n m g q Q H S w : ℕ} {z : FinalTime.Stage}
  {r : ScalarSample p T b} {h : 0 < r.beta} {hS : 0 < S} {u δ : Uniform.Fraction}

namespace LabelWindowResult
variable (a : LabelWindowResult P n m g q Q H S w z r h hS u δ)

def atIndex (j : ℕ) := a.tags[j]?

theorem atIndex_eq (j : ℕ) : (a.atIndex j).map Tagged.op = a.code[j]? := by
  rw [← a.decode,List.getElem?_map]
  rfl

theorem idle {j : ℕ} (hj : P H ≤ j) : a.atIndex j = none :=
  List.getElem?_eq_none (a.tag_length.trans hj)

end LabelWindowResult

namespace LabelScanResult
variable (a : LabelScanResult P n m g q Q H z r h u δ)

theorem local_cost (B : ℕ) (rev : Bool) (j : ℕ) :
    Within (P H) (P H) (a.port.ask B rev j) := by
  rw [a.port.correct]
  apply within_dispatch
  split
  · exact a.tag_bound.reverse.fits
  · exact a.tag_bound.fits

theorem steps (B : ℕ) (rev : Bool) (j : ℕ) :
    let y := a.port.ask B rev j
    y.nodes + y.probes + y.scans ≤ 3*P H+1 := by
  obtain ⟨hn,hp,hs⟩ := a.local_cost B rev j
  dsimp only at hn hp hs ⊢
  omega

end LabelScanResult
end CoulombDynamics.Leaf
