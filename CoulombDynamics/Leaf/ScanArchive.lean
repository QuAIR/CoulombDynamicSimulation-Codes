module

public import CoulombDynamics.Leaf.ScanReplay

/-!
# Numerical replay of the labelled scan factory

The only external source input to the scan is the prepared bank.
Its last column determines the address generator. The numerical
file recovers the exact labelled stream of the factory.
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
open CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor.Overlay
open Direct Precision
set_option synthInstance.maxSize 2048

theorem Direct.Job.archive_bound (x : Job) :
    Branch.archiveCost (Fintype.card x.fields) x.K x.q x.b x.d x.s x.R (x.K+1) 1
      (Branch.storeCost x.K 1+1) (bandsNeeded x.n x.m) ≤ archiveBudget x.H :=
  (archiveBound.property x).trans (Nat.le_add_left _ (WindowSpec.Load.archiveBound.val x.H))

theorem Direct.sizes {n m g q b Q H a : ℕ} {p : Parameters} {T : ℝ}
    {z : FinalTime.Stage} {r : ScalarSample p T b}
    (c : Guide z r n m q (ticket Q q) (b+H+2))
    (A : RawScheme (Port z r n m g q (clock Q H) (ticket Q q) (b+H+2)) a)
    (hn : n ≤ 2^H) (hm : m ≤ 2^H) (hg : g ≤ 2^H) (hq : q ≤ H)
    (hb : b ≤ H) (hQ : Q ≤ H) (hr : r.records n ≤ 2^H)
    (hc : c.address.size ≤ addressCost (internal Q q H) q (b+H+2))
    (hA : (Guide.checked A).budget ≤ cost
      (Fintype.card (Port z r n m g q (clock Q H) (ticket Q q) (b+H+2)))
      (internal Q q H) q b (clock Q H) (ticket Q q) (b+H+2) (bandsNeeded n m)) :
    Query.width (Fintype.card (c.workspace A)) (clock Q H) Q ≤ scanBudget H ∧
    ticket Q q + a + 2 + 1 ≤ scanBudget H ∧
    Branch.archiveCost (Fintype.card (Port z r n m g q (clock Q H) (ticket Q q) (b+H+2)))
      (internal Q q H) q b (clock Q H) (ticket Q q) (b+H+2) (internal Q q H+1) 1
      (Branch.storeCost (internal Q q H) 1+1) (bandsNeeded n m) ≤ archiveBudget H := by
  let j : Job := ⟨z,n,m,g,q,b,Q,H,p,T,r,c,a,A,hn,hm,hg,hq,hb,hQ,hr,hc,hA⟩
  have hsize := Job.meets (P:=scanBudget) Job.total_bound.property j
  exact ⟨hsize.1,j.labelBits (P:=scanBudget) hsize.2.2.2,j.archive_bound⟩

namespace Direct
variable {n m g q b d s R Q a k L : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b} {y : Bank p.sources}

theorem labels_pass (c : Guide z r n m q s R) (hy : y = slots r L) (hL : 2*r.records n ≤ 2^L)
    (A : RawScheme (Port z r n m g q d s R) a)
    (hc : Query.width (Fintype.card (c.workspace A)) d Q ≤ k)
    (hp : s+a+2+1 ≤ k)
    (hr : c.rate A Q ≤ k) (hd : 6+2+2*(Q+4)+20 ≤ k) :
    (((c.circuitTag A y hy hL hc).mono (le_refl _) hr hd).widen hp).annotated.code =
      labelsFrom c hy hL A hc hp := rfl

end Direct

def ScanReplays (P : Overhead) :=
  ∀ {n m g q b Q G H L : ℕ} {p : Parameters} {T : ℝ}
    (z : FinalTime.Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (y : Bank p.sources) (hy : y = slots r L) (hbank : 2*r.records n ≤ 2^L)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q) (hG : q ≤ G)
    (hmG : m ≤ 2^G) (hGH : G ≤ H) (hb : b ≤ H) (hQ : Q ≤ H)
    (hn' : n ≤ 2^H) (hg' : g ≤ 2^H) (hr : r.records n ≤ 2^H)
    (u δ : Uniform.Fraction) (hi : Interval (z.span r h n m q) u.value δ.value)
    (hδ : δ.value ≤ 1 / ((r.records n : ℝ)*2^24*((G:ℝ)+2)^5)) (hu : u.Fits H) (hd : δ.Fits H),
    let K := internal Q q H
    let d := clock Q H
    let s := ticket Q q
    let R := b+H+2
    let hm' := hmG.trans (Nat.pow_le_pow_right (by decide) hGH)
    let hs := shape (Q:=Q) hm' hr (by omega : 1 ≤ q) (hG.trans hGH) hb hr
    let hR : r.records n < 2^R :=
      hr.trans_lt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by unfold R; omega))
    let c := ((RecordCount.fromColumn y hy hbank).guide z hs hR).val
    Direct.Replay c hy hbank g d Q (Branch.precision K) (Tape.readCost (Branch.span K) 1)
      (Branch.bodyCost K q b d s R (K+1) 1 (bandsNeeded n m))
      (Branch.initCost K 1) (Branch.endCost K (Branch.storeCost K 1+1) s)
      (scanBudget H) (P H)
      (labelScanWithBank.build z r h y hy hbank hn hm hg hq hG hmG hGH hb hQ hn' hg' hr
        u δ hi hδ hu hd).tags

def archiveScan : ScanReplays archiveBudget := by
  intro n m g q b Q G H L p T z r h y hy hbank hn hm _hg hq hG hmG hGH hb hQ hn' hg' hr
    u δ hi hδ hu hd
  have hm' : m ≤ 2^H := hmG.trans (Nat.pow_le_pow_right (by decide) hGH)
  have hh : H ≤ internal Q q H := by unfold internal; omega
  have hshape := shape (Q:=Q) hm' hr (by omega : 1 ≤ q) (hG.trans hGH) hb hr
  have hR : r.records n < 2^(b+H+2) :=
    hr.trans_lt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega))
  let idx := RecordCount.fromColumn y hy hbank
  let key := idx.guide z hshape hR
  let pair := idx.engine z h g hshape hr (le_refl (b+H+2))
    ((RationalWord.load u hu).mono hh) ((RationalWord.load δ hd).mono hh)
  let ar := idx.archive z h g hshape hr (le_refl (b+H+2))
    ((RationalWord.load u hu).mono hh) ((RationalWord.load δ hd).mono hh)
  have hs := Direct.sizes key.val pair.val hn' hm' hg' (hG.trans hGH) hb hQ hr key.property
    (pair.property.1 (Guide.direction z r n m g q (clock Q H) (ticket Q q) (b+H+2)))
  refine Direct.Replay.ofArchive (c:=key.val) (hy:=hy) (hL:=hbank) (Q:=Q) (k:=scanBudget H)
    (lim:=archiveBudget H) (A:=pair.val) ar hs.2.2 hs.1 hs.2.1 ?_
  simp only [LabelScanResult.tags,labelScanWithBank,makeBankScanFactory]
  erw [Direct.labels_pass]
  dsimp only [key,idx]
  rfl

end CoulombDynamics.Leaf
