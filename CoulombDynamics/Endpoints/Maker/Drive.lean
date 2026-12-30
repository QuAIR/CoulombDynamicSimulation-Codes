module

public import CoulombDynamics.Endpoints.Maker.Table
public import CoulombDynamics.Partition.AddressedSolver
public import CoulombDynamics.Partition.MarkedDriver
public import CoulombDynamics.Partition.WindowLabels

/-!
# Instantiating the labelled window driver on all occupied rows
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Full

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open CoulombDynamics.Partition CoulombDynamics.Partition.ColorWord
open scoped Matrix.Norms.L2Operator Classical
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 420000

variable {n m g q b Q N : ℕ} {p : Parameters} {T : ℝ}
    {σ V : Type} {leaf : Overhead} {u δ : Fraction}

def drivePlan (c : Window.Driver leaf N Q (q+1) (treeBits g Q) m g (rowBits Q))
    (t : Program.Labelled (leaf (treeBits g Q)) c.table)
    (D : Window.System n m g N (rowBits Q) σ V)
    (j : Fin N ≃ V) (hN : 1 ≤ N)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ ColorWord.step Q)
    (hv : D.Valid (root j) Q (q+1) (1/256) τ)
    (hp : Window.Ready D Q (q+1) (1/256) τ (Real.exp (-(Q:ℝ)/4)) c.table) :
    Plan (Q:=Q) D j (Window.Driver.printBudget leaf) τ := by
  let v := Window.Driver.printBudget leaf
  have hS : 1 ≤ 2*N := by omega
  have hb := Window.Driver.budget_le_printBudget leaf (treeBits g Q)
  let x := c.walk v hS le_rfl hb
  let a := c.marked v hS le_rfl le_rfl t
  have hh := Window.Driver.addressed leaf c hS le_rfl
  have hc := hh.2.2.2.2.2.2 D (ξ:=1/256) (T:=τ) (by norm_num) le_rfl hτ hτ' hp
    (root j) hv (root_slots j).le
  exact ⟨c.resolve v (2*N),x,a,hh.2.2.2.1,hh.2.2.2.2.1,
    physical_target D j (p:=c.resolve v (2*N)) (δ:=τ) (Clean.of_operator hc)⟩

def makePlan (hp : Leaf.LabelWindowFactory leaf)
    (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q)
    (hq' : q ≤ Q) (hb : b ≤ Q) (hQ : 128 ≤ Q)
    (hn' : n ≤ 2^Q) (hm' : m ≤ 2^Q) (hN : 2*r.records n ≤ 2^Q)
    (hN₁ : 1 ≤ r.records n)
    (hu : Leaf.Interval (z.span r h n m q) u.value δ.value)
    (hd : δ.value ≤ 1 / (2^24*((treeSize Q:ℝ)+2)^6))
    (hstep : δ.value ≤ ColorWord.step Q)
    (hu' : u.Fits (treeBits g Q)) (hd' : δ.Fits (treeBits g Q)) :
    Plan (Q:=Q) (system z r h hn hm hg (by omega : 1 ≤ q) u.value (rowBits Q))
      (labelOrder r n).symm (Window.Driver.printBudget leaf) δ.value := by
  obtain ⟨hx,hy,hG,hw,_⟩ := treeBits_big g Q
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
    hg₀ (by omega) u δ hu hd hu' hd'
  have hw' : 2*r.records n < 2^rowBits Q := hN.trans_lt
    (Nat.pow_lt_pow_right (by decide) (by change Q < 2*Q+2; omega))
  have room : Window.Dispatch.Costs.Room (r.records n) Q (q+1) (rowBits Q)
      (treeBits g Q) := ⟨⟨hQ,by omega,hN₁,hw'⟩,hN,by omega,hw⟩
  have hq₁ : 1 ≤ q := by omega
  have hf := z.dense r h g hn hm hq₁
  let D := system z r h hn hm hg hq₁ u.value (rowBits Q)
  refine drivePlan (a.toWindowResult.driver room hm₀ hg₀) (a.driver_labelled room hm₀ hg₀)
    D _ hN₁ hu.span hstep (valid_system z r h hn hm hg hq₁ hu Q (rowBits Q)) ?_
  apply a.toWindowResult.ready hn hm hq₁ (simple hn) (index r n) (blank m hg)
    (smooth hf u.value) (recorded hf u.value) (speed:=1) (by omega) hw' _ (one_mul δ.value)
  intro s v
  rw [simple_cluster,one_mul,one_smul]
  rfl

end CoulombDynamics.FinalTime.Full
