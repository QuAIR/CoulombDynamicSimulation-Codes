module

public import CoulombDynamics.Workspace.Borrow.Piece
public import CoulombDynamics.Workspace.Borrow.MarkedDelivery
public import CoulombDynamics.Workspace.Borrow.MarkedWindow

/-!
# Constructing a labelled paired subinterval from its two rational clock words
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Model Matrix Execution CoulombDynamics.Partition CoulombDynamics.FinalTime
open CoulombDynamics.Partition.ColorWord
open CoulombDynamics.Frame (ScalarSample)
open CoulombDynamics.Uniform (Fraction replicaOrder)
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 2000000

variable {n S m g Q q C c k b : ℕ}
    {T : ℝ} {t δ : Fraction} {p : Parameters} {leaf v : Overhead}

def marked_piece (hp : Leaf.LabelWindowFactory leaf) (hd : Window.Addressed leaf v)
    (hv : Window.Driver.printBudget leaf (treeBits g Q) ≤ v (treeBits g Q))
    (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q)
    (hq' : q ≤ Q) (hb : b ≤ Q) (hQ : 128 ≤ Q)
    (hn' : n ≤ 2^Q) (hm' : m ≤ 2^Q) (hN : 2*r.records n ≤ 2^Q)
    (hN₁ : 1 ≤ r.records n) (hN₂ : r.records n ≤ (2+3*C)*n)
    (hlarge : Bounds.cutoff (paletteBase g C c v) Q ≤ n)
    (hk : 2*k ≤ n) (hc : n ≤ c*k)
    (hu : Leaf.Interval (z.span r h n m q) t.value δ.value)
    (hδ : δ.value ≤ 1 / (2^24*((treeSize Q:ℝ)+2)^6))
    (hδ' : 32*δ.value ≤ outerStep (paletteBase g C c v Q) Q)
    (hu' : t.Fits (treeBits g Q)) (ht' : δ.Fits (treeBits g Q)) :
    let U := childRate g v
    let B := paletteBase g C c v
    Execution.MarkedBuilt (Paired (donors n k hk))
      (Frame.ordered (Leaf.affine (generator (z.table r h n m g q)) t.value δ.value) 1)
      (segmentError (Bounds.allowance B U) Q (r.records n))
      (Bounds.space B g Q)
      ((n:ℝ)*Bounds.gates B U g (2+3*C) Q)
      (n*Bounds.gates B U g (2+3*C) Q) n (streamRate B U g (2+3*C) Q) := by
  let U := childRate g v
  let B := paletteBase g C c v
  let N := total n r.Replica
  let S := 2*N/(B Q)
  have hN₀ := (packed_count r n).1
  have hNP := (packed_count r n).2.1
  have hN' : 2*N ≤ 2^Q := by unfold N; omega
  have hQ' : 4 ≤ Q := by omega
  have h₀ := Bounds.ample hQ' g U hlarge hN₀ (hNP.trans hN₂) hc
  have hR := h₀.1
  have hS := h₀.2.1
  have hs := h₀.2.2.1
  have hl := h₀.2.2.2.2
  have hpos' : 1 ≤ S := (Nat.le_add_left 1 _).trans hs
  let x := marked_window hp hd hv z r h hn hm hg hq hq' hb hQ hn' hm' hN hpos'
    (Nat.div_le_self (2*N) (B Q)) hu hδ (le_min_iff.mp hδ').2 hu' ht'
  have hB := (Bounds.base_bounds g (2+3*C) c U Q).1
  have hB' := (Bounds.base_bounds g (2+3*C) c U Q).2.1
  have hflow := z.flow r h g hn hm (by omega : 1 ≤ q)
  dsimp only
  refine (marked_deliver (B:=B) (U:=U) (C:=2+3*C) (S:=S) (packable z r h g hn hm hq) hu.left hu.right hu.span
    (replicaOrder r) (Leaf.Source.src r (rowBits Q)) (blankRecord m hg)
    hn hm hQ hq' hm' hB hB' hk le_rfl hS hl hs hR hN' hNP hN₁ hN₂ hδ'
    x.p x.length x.printable x.walk x.marked x.runs).mapTarget ?_
  simp only [Leaf.affine_ordered hflow.continuous hflow.skew,mul_one]
  rfl

end CoulombDynamics.Workspace.Borrow
