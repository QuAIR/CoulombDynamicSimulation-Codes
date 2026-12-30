module

public import CoulombDynamics.Leaf.WindowReplay

/-!
# Numerical replay of the labelled window factory

The budget is independent of the physical sample and the requested
interval. The transmitted pages recover the exact labels emitted by
the window factory, including the gate positions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open CoulombDynamics.Execution CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
open WindowSpec Precision
open scoped Classical
set_option synthInstance.maxSize 2048

theorem WindowSpec.Load.archive_bound (x : Load) :
    Branch.WindowData.archiveCost x.portSize (internal x.Q x.q x.H) x.q x.b (clock x.Q x.H)
      (ticket x.Q x.q) x.R x.w (bandsNeeded x.n x.m) ≤ archiveBudget x.H :=
  (archiveBound.property x).trans (Nat.le_add_right _ (Direct.Job.archiveBound.val x.H))

def WindowReplays (P : Overhead) :=
  ∀ {n m g q b Q G H w R t : ℕ} {p : Parameters} {T : ℝ}
    (z : FinalTime.Stage) (r : ScalarSample p T b) (h : 0 < r.beta) (hw : 0 < w)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q) (hG : q ≤ G)
    (hmG : m ≤ 2^G) (hwG : w ≤ G) (hGH : G ≤ H) (hRH : R ≤ H) (ht : b+t+2 ≤ R)
    (hQ : Q ≤ H) (hn' : n ≤ 2^H) (hg' : g ≤ 2^H) (hr : r.records n ≤ 2^t)
    (u δ : Uniform.Fraction) (hi : Interval (z.span r h n m q) u.value δ.value)
    (hδ : δ.value ≤ 1 / (2^24*((G:ℝ)+2)^6)) (hu : u.Fits H) (hd : δ.Fits H),
    let K := internal Q q H
    let d := clock Q H
    let s := ticket Q q
    let j := Branch.WindowData.readCost K R q w
    WindowSpec.Replay z n m g q w d s R Q (Branch.precision K) (Tape.readCost (Branch.span K) 1)
      (Branch.bodyCost K q b d s R (Branch.WindowData.headerCost R) j (bandsNeeded n m))
      (Branch.initCost K j) (Branch.endCost K (Branch.WindowData.writeCost K R q w) s)
      (windowBudget H) (P H) hw
      (labelWindowFactory.build z r h hw hn hm hg hq hG hmG hwG hGH hRH ht hQ hn' hg' hr
        u δ hi hδ hu hd).tags

set_option maxHeartbeats 800000 in
def archiveWindow : WindowReplays archiveBudget := by
  intro n m g q b Q G H w R t p T z r h hw hn hm _hg hq hG hmG hwG hGH hRH ht hQ
    hn' hg' hr u δ hi hδ hu hd
  have hm' : m ≤ 2^H := hmG.trans (Nat.pow_le_pow_right (by decide) hGH)
  have hr' : r.records n ≤ 2^H := hr.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hw' : w ≤ 2^H := (hwG.trans hGH).trans Nat.lt_two_pow_self.le
  have hh : H ≤ internal Q q H := by unfold internal; omega
  have hshape := shape (Q:=Q) hm' hr' (by omega : 1 ≤ q) (hG.trans hGH) (by omega) hw'
  let pair := Branch.WindowData.engine z h g hshape hw hr ht
    ((RationalWord.load u hu).mono hh) ((RationalWord.load δ hd).mono hh)
  let ar := Branch.WindowData.archive z h g hshape hw hr ht
    ((RationalWord.load u hu).mono hh) ((RationalWord.load δ hd).mono hh)
  have bill := billed (P:=windowBudget) (b:=b) Load.allowance_bound.property
    hn' hm' hg' (hG.trans hGH) (hwG.trans hGH) hRH (by omega) hQ pair.val
    (pair.property.1 (direction z n m g q w (clock Q H) (ticket Q q) R))
  have cap := (cap_bound (head m g R hw) _ bill.1).fst
  let x : Load := ⟨z,n,m,g,q,w,R,b,Q,H,0,0,hn',hm',hg',hG.trans hGH,hwG.trans hGH,hRH,
    by omega,hQ,Nat.zero_le _,Nat.zero_le _⟩
  refine WindowSpec.Replay.ofArchive ar x.archive_bound cap bill.2 ?_
  rfl

end CoulombDynamics.Leaf
