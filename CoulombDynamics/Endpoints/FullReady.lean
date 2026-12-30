module

public import CoulombDynamics.Execution.Source
public import CoulombDynamics.Endpoints.FullSystem

/-!
# Realizing the common leaf program for the unsplit catalogue
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Full

open Model Execution CoulombDynamics.Frame

open CoulombDynamics.Partition CoulombDynamics.Partition.ColorWord Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g N q b Q w : ℕ} {p : Parameters} {T u δ : ℝ} {leaf : Overhead}

theorem ready (hp : Leaf.PrintWindow leaf)
    (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q)
    (hq' : q ≤ Q) (hb : b ≤ Q) (hQ : 128 ≤ Q)
    (hn' : n ≤ 2^Q) (hm' : m ≤ 2^Q) (hN : 2*r.records n ≤ 2^Q)
    (hu : Leaf.Interval (z.span r h n m q) u δ)
    (hd : δ ≤ 1 / (2^24*((treeSize Q:ℝ)+2)^6))
    (hu' : Height (treeBits g Q) u) (hd' : Height (treeBits g Q) δ) :
    ∃ a : Program (Window.LeafBus Q (rowBits Q) m g ⊕ Fin (leaf (treeBits g Q))),
      Program.Printable (leaf (treeBits g Q)) a ∧ a.length ≤ leaf (treeBits g Q) ∧
      Window.Ready (system z r h hn hm hg (by omega : 1 ≤ q) u (rowBits Q)) Q (q+1) (1/256) δ
        (Real.exp (-(Q:ℝ)/4)) a := by
  obtain ⟨hx,hy,hG,hw,_⟩ := treeBits_big g Q
  have hz := treeSize_ge Q
  have ht : b+Q+2 ≤ rowBits Q := by change _ ≤ 2*Q+2; omega
  have h₄ : 4 ≤ Q := by omega
  obtain ⟨c,hsrc,hc,hc'⟩ := Window.catalog_solver hp z r h hn hm hg hq (hq'.trans hz)
    (hm'.trans (Nat.pow_le_pow_right (by decide) hz)) (treeSize_leaves h₄)
    hG hw ht h₄ hx (hn'.trans (Nat.pow_le_pow_right (by decide) hx))
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hy))
    (by omega) u δ hu hd hu' hd'
  have hq₁ : 1 ≤ q := by omega
  have hf := z.dense r h g hn hm hq₁
  refine ⟨Code.compile c,hsrc.compile,(Code.length_compile _).le.trans hc,?_⟩
  apply hc' (simple hn) (index r n) (blank m hg) (smooth hf u) (recorded hf u)
    (speed:=1) (by omega) _ _ (one_mul δ)
  · exact hN.trans_lt (pow_lt_pow_right₀ (by decide)
      (by change Q < 2*Q+2; omega))
  intro s v
  rw [simple_cluster,one_mul,one_smul]
  rfl

end CoulombDynamics.FinalTime.Full
