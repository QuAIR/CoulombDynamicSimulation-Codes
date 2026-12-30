module

public import CoulombDynamics.Leaf.Factory
public import CoulombDynamics.Uniform.Stream.Tagged

/-!
# Rational gate sources for both certified generators

Each instruction is generated together with its two rational labels.
The direct scan keeps the loop structure and permits random access in
both directions. Erasing labels recovers the original certified output.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Frame CoulombDynamics.Model
open CoulombDynamics.Partition CoulombDynamics.Uniform
open scoped Classical

set_option synthInstance.maxSize 2048

variable {p : Parameters} {T : ℝ} {b : ℕ}

structure LabelWindowResult (P : Overhead) (n m g q Q H S w : ℕ)
    (z : FinalTime.Stage) (r : ScalarSample p T b) (h : 0 < r.beta) (hS : 0 < S)
    (u δ : Uniform.Fraction) extends WindowResult P n m g q Q H S w z r h hS u δ where
  labelled : Code.Labelled (P H) code

structure LabelScanResult (P : Overhead) (n m g q Q H : ℕ)
    (z : FinalTime.Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (u δ : Uniform.Fraction) extends ScanResult P n m g q Q H z r h u δ where
  annotated : Uniform.Annotated (P H) stream

section
variable {P : Overhead} {n m g q Q H S w : ℕ} {z : FinalTime.Stage}
  {r : ScalarSample p T b} {h : 0 < r.beta} {hS : 0 < S} {u δ : Uniform.Fraction}

namespace LabelWindowResult
variable (a : LabelWindowResult P n m g q Q H S w z r h hS u δ)

def tags := a.labelled.tags

theorem decode : a.tags.map Tagged.op = a.code := a.labelled.decode

theorem tag_length : a.tags.length ≤ P H := a.labelled.length.trans_le a.length

end LabelWindowResult

namespace LabelScanResult
variable (a : LabelScanResult P n m g q Q H z r h u δ)

def tags := a.annotated.code

theorem decode : a.tags.map Tagged.op = a.stream := a.annotated.decode

theorem tag_bound : a.tags.Bound (P H) (P H) ((r.records n+1)*(P H)) :=
  a.bound.of_map a.decode

theorem tag_length : a.tags.emit.length ≤ r.records n * P H :=
  (a.annotated.labelled a.toScanResult.walk).length.trans_le a.length

def port : Uniform.Stream.Port a.tags := a.annotated.port

theorem ask_eq (B : ℕ) (rev : Bool) (j : ℕ) :
    (a.port.ask B rev j).map Tagged.op =
      Stream.Cursor.dispatch B (if rev then a.stream.reverse else a.stream) j :=
  a.annotated.ask_eq B rev j

end LabelScanResult
end

structure LabelWindowFactory (P : Overhead) where
  build : ∀ {n m g q b Q G H S w t : ℕ} {p : Parameters} {T : ℝ}
    (z : FinalTime.Stage) (r : ScalarSample p T b) (h : 0 < r.beta) (hS : 0 < S),
    1 ≤ n → 1 ≤ m → 1 ≤ g → 32 ≤ q → q ≤ G → m ≤ 2^G → S ≤ G →
    G ≤ H → w ≤ H → b+t+2 ≤ w → Q ≤ H → n ≤ 2^H → g ≤ 2^H → r.records n ≤ 2^t →
    ∀ u δ : Uniform.Fraction, Interval (z.span r h n m q) u.value δ.value →
      δ.value ≤ 1 / (2^24*((G:ℝ)+2)^6) →
      u.Fits H → δ.Fits H → LabelWindowResult P n m g q Q H S w z r h hS u δ

structure LabelScanFactory (P : Overhead) where
  build : ∀ {n m g q b Q G H : ℕ} {p : Parameters} {T : ℝ}
    (z : FinalTime.Stage) (r : ScalarSample p T b) (h : 0 < r.beta),
    1 ≤ n → 1 ≤ m → 1 ≤ g → 32 ≤ q → q ≤ G → m ≤ 2^G →
    G ≤ H → b ≤ H → Q ≤ H → n ≤ 2^H → g ≤ 2^H → r.records n ≤ 2^H →
    ∀ u δ : Uniform.Fraction, Interval (z.span r h n m q) u.value δ.value →
      δ.value ≤ 1 / ((r.records n : ℝ)*2^24*((G:ℝ)+2)^5) →
      u.Fits H → δ.Fits H → LabelScanResult P n m g q Q H z r h u δ

def LabelWindowFactory.windowFactory {P : Overhead} (f : LabelWindowFactory P) :
    WindowFactory P where
  build z r h hS hn hm hg hq hG hm' hSG hH hw hb hQ hn' hg' hr u δ hi hd hu ht :=
    (f.build z r h hS hn hm hg hq hG hm' hSG hH hw hb hQ hn' hg' hr u δ hi hd hu ht).toWindowResult

def LabelScanFactory.scanFactory {P : Overhead} (f : LabelScanFactory P) : ScanFactory P where
  build z r h hn hm hg hq hG hm' hH hb hQ hn' hg' hr u δ hi hd hu ht :=
    (f.build z r h hn hm hg hq hG hm' hH hb hQ hn' hg' hr u δ hi hd hu ht).toScanResult

end CoulombDynamics.Leaf
