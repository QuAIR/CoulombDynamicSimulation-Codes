module

public import CoulombDynamics.Workspace.Borrow.MarkedDrive
public import CoulombDynamics.Partition.WindowLabels
public import CoulombDynamics.Partition.MarkedDriver

/-!
# Labelling the rounded physical interval to a packed window

All program data come from the input window factory and the fixed
numerical driver. The generator matrix and its slicing proofs certify
the action of the resulting stream.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Model CoulombDynamics.Partition CoulombDynamics.FinalTime
open CoulombDynamics.Partition.ColorWord
open CoulombDynamics.Frame (ScalarSample)
open CoulombDynamics.Uniform (Fraction replicaOrder)
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000

variable {n m g Q q S b : ℕ} {p : Parameters} {T : ℝ} {t δ : Fraction} {leaf v : Overhead}

def marked_window (hp : Leaf.LabelWindowFactory leaf) (hd : Window.Addressed leaf v)
    (hv : Window.Driver.printBudget leaf (treeBits g Q) ≤ v (treeBits g Q))
    (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q)
    (hq' : q ≤ Q) (hb : b ≤ Q) (hQ : 128 ≤ Q)
    (hn' : n ≤ 2^Q) (hm' : m ≤ 2^Q) (hN : 2*r.records n ≤ 2^Q)
    (hS : 1 ≤ S) (hS' : S ≤ 2*total n r.Replica)
    (hu : Leaf.Interval (z.span r h n m q) t.value δ.value)
    (hδ : δ.value ≤ 1 / (2^24*((treeSize Q:ℝ)+2)^6))
    (hδ' : 32*δ.value ≤ step Q)
    (hu' : t.Fits (treeBits g Q)) (ht' : δ.Fits (treeBits g Q)) :
    MarkedChild (content z r h hn hm hg hq hu Q) S Q q (childRate g v Q) δ.value := by
  have hx := (treeBits_big g Q).1
  have hy := (treeBits_big g Q).2.1
  have hG := (treeBits_big g Q).2.2.1
  have hw := (treeBits_big g Q).2.2.2.1
  have hz := treeSize_ge Q
  have ht : b+Q+2 ≤ rowBits Q := by change _ ≤ 2*Q+2; omega
  have h₄ : 4 ≤ Q := by omega
  have hβ : 0 < maxColors Q := by have := maxColors_ge h₄; omega
  have hR : 0 < leafWidth Q := by unfold leafWidth; positivity
  have hm₀ := hm'.trans (Nat.pow_le_pow_right (by decide) hx)
  have hg₀ : g ≤ 2^treeBits g Q :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hy)
  let a := hp.build z r h hR hn hm hg hq (hq'.trans hz)
    (hm'.trans (Nat.pow_le_pow_right (by decide) hz)) (treeSize_leaves h₄)
    hG hw ht hx (hn'.trans (Nat.pow_le_pow_right (by decide) hx))
    hg₀ (by omega) t δ hu hδ hu' ht'
  let A := content z r h hn hm hg hq hu Q
  have hcount := (packed_count r n).2.1
  have hw' : 2*total n r.Replica < 2^rowBits Q :=
    (show 2*total n r.Replica ≤ 2^Q by omega).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by change Q < 2*Q+2; omega))
  have room : Window.Dispatch.Costs.Room (total n r.Replica) Q (q+1) (rowBits Q)
      (treeBits g Q) := ⟨⟨hQ,by omega,by omega,hw'⟩,by omega,by omega,hw⟩
  let gateTable := a.driver_labelled room hm₀ hg₀
  let cursor := (a.toWindowResult.driver room hm₀ hg₀).marked v hS hS' hv gateTable
  refine marked_branch hd ((Window.Driver.budget_le_printBudget leaf _).trans hv) A
    (a.toWindowResult.driver room hm₀ hg₀) hS hS' hu.span hδ' gateTable cursor ?_
  exact a.toWindowResult.ready hn hm (by omega) (pairedCatalog r.Replica hn) (packedIndex n (replicaOrder r))
    (blankRecord m hg) A.smooth A.recorded (speed:=1/32) (τ:=32*δ.value) (by omega) hw'
    (clock_eq z r h hn hm hg hq hu Q) (by ring)

end CoulombDynamics.Workspace.Borrow
