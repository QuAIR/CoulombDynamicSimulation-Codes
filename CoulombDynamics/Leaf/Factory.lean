module

public import CoulombDynamics.Leaf.PrintWindow
public import CoulombDynamics.Endpoints.PrintScan
public import CoulombDynamics.Uniform.Fraction

/-!
# Certified query generators with rational clock inputs

The two generators return executable code and its specification together.
For a direct scan the record loop is retained as a stream. A window has
one circuit for all admissible arrangements of the packed records.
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

structure WindowResult (P : Overhead) (n m g q Q H S w : ℕ)
    (z : FinalTime.Stage) (r : ScalarSample p T b) (h : 0 < r.beta) (hS : 0 < S)
    (u δ : Uniform.Fraction) where
  code : Code (Window.Array S w m g ⊕ Fin (P H))
  printable : Code.Printable (P H) code
  length : code.length ≤ P H
  off : ∀ x : Bits (Window.Array S w m g), x (WindowSpec.head m g w hS) ≠ 1 →
    Sends (Code.compile code) (Sum.elim x 0) (Sum.elim x 0)
  clean : ∀ {V : Type} [DecidableEq V] {W den slots : ℕ}
      (C : Catalog (Label n r.Replica) V) (e : Fin W ↪ V) (index : V → ℕ)
      (hslots : W ≤ slots) (hcap : slots ≤ S),
      W < 2^w → den < 2^w → den * W ≤ 8*r.records n →
      ∀ x : WindowSpec.spectator C.pack e m g,
      Clean ((Window.embedding C.pack C.decode e index (Source.src r w) 1 hslots hcap
        den m g (WindowSpec.decoded C)).trans (pad _ (Fin (P H))))
        (fun _ => True) (Code.compile code)
        (ordered (affine (WindowSpec.generator C e den (z.table r h n m g q) x)
          u.value δ.value) 1) (unitError Q)

structure ScanResult (P : Overhead) (n m g q Q H : ℕ)
    (z : FinalTime.Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (u δ : Uniform.Fraction) where
  stream : Uniform.Stream (Instruction (Wires n (RecordWires m g) (Fin (P H))))
  bound : stream.Bound (P H) (P H) ((r.records n+1)*(P H))
  printable : Code.Printable (P H) stream.emit
  clean : Clean (legal n m g _) (fun _ => True) (Code.compile stream.emit)
    (ordered (affine (FinalTime.generator (z.table r h n m g q)) u.value δ.value) 1)
    (unitError Q)
  length : stream.emit.length ≤ r.records n * P H

namespace ScanResult
variable {P : Overhead} {n m g q Q H : ℕ} {z : FinalTime.Stage} {r : ScalarSample p T b}
  {h : 0 < r.beta} {u δ : Uniform.Fraction} (a : ScanResult P n m g q Q H z r h u δ)

/-- Only streaming clients that request the full list have to materialize it. -/
def code : Code (Wires n (RecordWires m g) (Fin (P H))) := a.stream.emit

def walk : Uniform.Walk (r.records n) (P H) (P H) a.code :=
  ⟨a.stream,rfl,a.bound⟩

end ScanResult

structure WindowFactory (P : Overhead) where
  build : ∀ {n m g q b Q G H S w t : ℕ} {p : Parameters} {T : ℝ}
    (z : FinalTime.Stage) (r : ScalarSample p T b) (h : 0 < r.beta) (hS : 0 < S),
    1 ≤ n → 1 ≤ m → 1 ≤ g → 32 ≤ q → q ≤ G → m ≤ 2^G → S ≤ G →
    G ≤ H → w ≤ H → b+t+2 ≤ w → Q ≤ H → n ≤ 2^H → g ≤ 2^H → r.records n ≤ 2^t →
    ∀ u δ : Uniform.Fraction, Interval (z.span r h n m q) u.value δ.value →
      δ.value ≤ 1 / (2^24*((G:ℝ)+2)^6) →
      u.Fits H → δ.Fits H → WindowResult P n m g q Q H S w z r h hS u δ

structure ScanFactory (P : Overhead) where
  build : ∀ {n m g q b Q G H : ℕ} {p : Parameters} {T : ℝ}
    (z : FinalTime.Stage) (r : ScalarSample p T b) (h : 0 < r.beta),
    1 ≤ n → 1 ≤ m → 1 ≤ g → 32 ≤ q → q ≤ G → m ≤ 2^G →
    G ≤ H → b ≤ H → Q ≤ H → n ≤ 2^H → g ≤ 2^H → r.records n ≤ 2^H →
    ∀ u δ : Uniform.Fraction, Interval (z.span r h n m q) u.value δ.value →
      δ.value ≤ 1 / ((r.records n : ℝ)*2^24*((G:ℝ)+2)^5) →
      u.Fits H → δ.Fits H → ScanResult P n m g q Q H z r h u δ

theorem WindowFactory.printWindow {P : Overhead} (f : WindowFactory P) : PrintWindow P := by
  intro n m g q b Q G H S w t p T z r h hS hn hm hg hq hG hm' hSG hH hw hb hQ hn' hg' hr
    u δ hi hd hu ht
  obtain ⟨i,k,hk,hi',hk',rfl⟩ := hu
  obtain ⟨j,l,hl,hj',hl',rfl⟩ := ht
  let a := f.build z r h hS hn hm hg hq hG hm' hSG hH hw hb hQ hn' hg' hr
    ⟨i,k⟩ ⟨j,l⟩ hi hd ⟨hk,hi',hk'⟩ ⟨hl,hj',hl'⟩
  exact ⟨a.code,a.printable,a.length,a.off,a.clean⟩

theorem ScanFactory.printScan {P : Overhead} (f : ScanFactory P) : FinalTime.PrintScan P := by
  intro n m g q b Q G H p T z r h hn hm hg hq hG hm' hH hb hQ hn' hg' hN u δ hi hd hu ht
  obtain ⟨i,k,hk,hi',hk',rfl⟩ := hu
  obtain ⟨j,l,hl,hj',hl',rfl⟩ := ht
  let a := f.build z r h hn hm hg hq hG hm' hH hb hQ hn' hg' hN
    ⟨i,k⟩ ⟨j,l⟩ hi hd ⟨hk,hi',hk'⟩ ⟨hl,hj',hl'⟩
  exact ⟨a.code,a.printable,⟨a.walk⟩,a.clean,a.length⟩

end CoulombDynamics.Leaf
