module

public import CoulombDynamics.Leaf.TagSource
public import CoulombDynamics.Leaf.LabelAccess
public import CoulombDynamics.Execution.Polynomial

/-!
# Local costs for indexed rows and tagged requests

Prefix construction and restoration are charged once per input. A
probe can inspect at most one local row of the scan table. Even if its
prefix search is repeated for each bit in that row, the request budget
remains polynomial in the precision and independent of the row count.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Model CoulombDynamics.Frame
open CoulombDynamics.Workspace CoulombDynamics.Partition
open CoulombDynamics.Workspace.Borrow.Lookup
open CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor
open CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor.Overlay
open CoulombDynamics.Uniform.Machine

set_option synthInstance.maxSize 2048
variable {p : Parameters} {T : ℝ} {b n L R H m g : ℕ} {r : ScalarSample p T b}

namespace Direct

attribute [local instance] sourceAddress

theorem sourceLine_size (hR : r.records n < 2^R) (y : Bank p.sources)
    (hy : y = slots r L) (hL : 2*r.records n ≤ 2^L) (i : Fin (rowCount n y)) :
    (sourceLine hR y hy hL i).tags.length ≤ 10*R + 2 + 5*(5+6*R) := by
  refine (sourceLine hR y hy hL i).length.trans_le ?_
  unfold Scan.visit
  refine (Borrow.onEqual_length _ _).trans ?_
  rw [Scan.length_addConstant,Window.position_count]

theorem quantumLine_size (hR : r.records n < 2^R) (i : Fin n) :
    (quantumLine n r hR (RecordWires m g) i).tags.length ≤
      10*R + 2 + 5*(3*Fintype.card (RecordWires m g)) := by
  refine (quantumLine n r hR (RecordWires m g) i).length.trans_le ?_
  unfold Scan.visit
  refine (Borrow.onEqual_length _ _).trans ?_
  rw [Scan.swapOne_length]

theorem row_size (hb : b ≤ H) (hm : m ≤ 2^H) (hg : g ≤ 2^H) (hR : R ≤ b+H+2) :
    10*R + 2 + 5*(5+6*R) ≤ 160*(H+1) ∧
    10*R + 2 + 5*(3*Fintype.card (RecordWires m g)) ≤ 160*(H+1) := by
  have hc : Nat.clog 2 (2*m+1) ≤ H+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have : 0 < (2:ℕ)^H := by positivity
    omega
  have hs := Nat.clog_le_of_le_pow hg
  rw [card_recordWires]
  omega

theorem zero_sources (n : ℕ) (y : Bank 0) : rowCount n y = n+1 := rfl

theorem source_reads (y : Bank p.sources) (hy : y = slots r L)
    (hL : 2*r.records n ≤ 2^L) (i : Fin (rowCount n y)) (k : ℕ) (hk : k ≤ L) :
    let j := ReadCursor.address p.sources L (column y) (i.val-n-1) k
    j ≤ p.sources ∧ column y j ≤ 2^L := by
  subst y
  obtain ⟨hs,_,hd⟩ := sizes r hL
  have hc : Column r.coarse.copies (column (slots r L)) :=
    (indexed (x:=raw r) (fun _ => rfl) hd).1
  have hi : i.val < r.records n := i.isLt.trans_eq (rowCount_eq rfl hL)
  exact ReadCursor.readable (hc.limit hd) hs (by omega) hk

def indexingFactor := factor combine + factor recover + 8

def accessFactor := ReadCursor.constant + factor recover + 3

theorem index_cost (s L : ℕ) :
    setupTime s + resetTime s ≤ indexingFactor*s ∧
    setupStorage L + storage recover L ≤ indexingFactor*(L+1) ∧
    accessTime L ≤ accessFactor*(L+1) ∧ accessStorage L ≤ accessFactor*(L+1) := by
  obtain ⟨hi,hs,ht,hw⟩ := costs_in_place s L
  refine ⟨?_,?_,ht,hw⟩
  · refine (Nat.add_le_add hi (reset_cost s)).trans ?_
    unfold indexingFactor
    exact le_of_eq (by ring)
  · refine (Nat.add_le_add hs (costs recover s L).2).trans ?_
    simp only [indexingFactor,Nat.add_mul]
    omega

theorem ready (hL : 2*r.records n ≤ 2^L) (k : ℕ) (hk : k ≤ p.sources) :
    rowCount n (slots r L) = r.records n ∧ reset L (slots r L) = raw r ∧
    (∀ i, ((scan L)^[k] (0,raw r)).2 i ≤ 2^L) ∧
    (∀ i, ((reverseStep L)^[k] (0,slots r L)).2 i ≤ 2^L) := by
  obtain ⟨hs,_,hd⟩ := sizes r hL
  exact ⟨rowCount_eq rfl hL,restored r hL,
    (scan_bound (x:=raw r) (fun _ => rfl) hd hs _ hk).2,(Overlay.peak r hL hk).2⟩

end Direct

namespace LabelScanResult
variable {P : Overhead} {q Q : ℕ} {z : FinalTime.Stage} {h : 0 < r.beta}
  {u δ : Uniform.Fraction} (a : LabelScanResult P n m g q Q H z r h u δ)

def probePrice (L H : ℕ) := (1+accessTime L)*(160*(H+1)+1)

def requestBudget (t H : ℕ) := t+1 + t*((1+Direct.accessFactor*(H+2))*(160*(H+1)+1)) + t

def requestOverhead (P : Overhead) : Overhead :=
  P + 1 + P*((1 + Overhead.const Direct.accessFactor * (Overhead.input+2)) *
    (160*(Overhead.input+1)+1)) + P

theorem requestOverhead_eq (P : Overhead) (H : ℕ) :
    requestOverhead P H = requestBudget (P H) H := rfl

theorem request_cost (hL : L ≤ H+1) (B : ℕ) (rev : Bool) (j : ℕ) :
    let e := a.port.ask B rev j
    e.nodes + e.probes * probePrice L H + e.scans ≤ requestOverhead P H := by
  obtain ⟨hn,hp,hs⟩ := a.local_cost B rev j
  have ht := (Direct.index_cost p.sources L).2.2.1.trans
    (Nat.mul_le_mul_left Direct.accessFactor (Nat.succ_le_succ hL))
  exact Nat.add_le_add (Nat.add_le_add hn (Nat.mul_le_mul hp
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left ht 1)))) hs

end LabelScanResult
end CoulombDynamics.Leaf
