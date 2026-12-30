module

public import CoulombDynamics.Leaf.DirectScan
public import CoulombDynamics.Leaf.LabelAccess
public import CoulombDynamics.Leaf.TagDirect
public import CoulombDynamics.Leaf.IndexedGuide
public import CoulombDynamics.Leaf.IndexedEngine

/-!
# Generating the labelled direct scan

The witness is the loaded clock query followed by the recovered
short segment. Its stream walks the physical records in their explicit
split-source order.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open CoulombDynamics.Model CoulombDynamics.Frame
open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

open BoundedBy

open Direct Precision

theorem Direct.Job.labelBits {P : Overhead} (j : Job) (h : j.printBits ≤ P j.H) :
    j.s+j.a+2+1 ≤ P j.H := by
  have ha : j.a ≤ (Guide.checked j.A).budget := by
    rw [Checked.budget]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  unfold Job.printBits at h
  omega

set_option maxHeartbeats 1200000 in
def makeBankScanFactory (P : Overhead) (hP : ∀ j : Job, j.total ≤ P j.H) : BankScanFactory P := by
  refine ⟨?_⟩
  intro n m g q b Q G H L p T z r h y hy hbank hn hm _hg hq hG hmG hGH hb hQ hn' hg' hr
    u δ hi hδ hu hd
  have hm' : m ≤ 2^H := hmG.trans (Nat.pow_le_pow_right (by decide) hGH)
  have hN : 1 ≤ r.records n := le_trans hn (by rw [ScalarSample.records,recordCount_eq]; omega)
  have hh : H ≤ internal Q q H := by unfold internal; omega
  have hshape := shape (Q:=Q) hm' hr (by omega : 1 ≤ q) (hG.trans hGH) hb hr
  have hR : r.records n < 2^(b+H+2) :=
    hr.trans_lt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega))
  let idx := RecordCount.fromColumn y hy hbank
  obtain ⟨c,hc⟩ := idx.guide z hshape hR
  obtain ⟨A,hA,hworks⟩ := idx.engine z h g hshape hr (le_refl (b+H+2))
    ((RationalWord.load u hu).mono hh) ((RationalWord.load δ hd).mono hh)
  let j : Job := ⟨z,n,m,g,q,b,Q,H,p,T,r,c,_,A,hn',hm',hg',hG.trans hGH,hb,hQ,hr,hc,
    hA (Guide.direction z r n m g q (clock Q H) (ticket Q q) (b+H+2))⟩
  obtain ⟨hw,hgates,hdepth,hprint⟩ := Job.meets hP j
  have hw' : Query.width (Fintype.card (c.workspace A)) (clock Q H) Q ≤ P H := hw
  let pass := ((c.circuitTag A y hy hbank hw').mono (le_refl (r.records n)) hgates hdepth).widen
    (j.labelBits (P:=P) hprint)
  refine ⟨⟨pass.walk.code,pass.walk.bound,?_,?_,?_⟩,pass.annotated⟩
  · rw [pass.walk.emit]
    exact pass.printable
  · rw [pass.walk.emit]
    have ha := short_scan z (by exact_mod_cast hmG : (m:ℝ) ≤ 2^G) (by omega : 1 ≤ q) hG hN hδ
    have hL := speed_le z (by exact_mod_cast hn' : (n:ℝ) ≤ 2^H)
      (by exact_mod_cast hm' : (m:ℝ) ≤ 2^H) (by omega : 1 ≤ q) (hG.trans hGH)
      (by exact_mod_cast hr : (r.records n:ℝ) ≤ 2^H) hb
    exact Guide.clean hn hm hq hi ha c A hworks hL le_rfl hw'
  · rw [pass.walk.emit]
    exact ((c.circuitPass A hN hw').mono (le_refl (r.records n)) hgates hdepth).length

def labelScanWithBank : BankScanFactory scanBudget :=
  makeBankScanFactory scanBudget Job.total_bound.property

def labelScanFactory : LabelScanFactory scanBudget :=
  labelScanWithBank.labelScanFactory

end CoulombDynamics.Leaf
