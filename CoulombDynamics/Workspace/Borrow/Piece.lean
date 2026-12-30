module

public import CoulombDynamics.Workspace.Borrow.Delivery

/-!
# Fitting and simulating one physical piece

The same proof covers the bare, rotation and central generators. Their
durations and normalization enter through the physical interval contract.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Model Matrix Execution CoulombDynamics.Partition CoulombDynamics.FinalTime
open CoulombDynamics.Partition.ColorWord
open CoulombDynamics.Frame (ScalarSample)
open CoulombDynamics.Uniform (Height replicaOrder)
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 2000000

variable {n S m g Q q C c k b : ℕ}
    {T t δ : ℝ} {p : Parameters} {leaf v : Overhead}

def paletteBase (g C c : ℕ) (v : Overhead) : Overhead :=
  Bounds.base g (2+3*C) c (childRate g v)

theorem piece (hp : Leaf.PrintWindow leaf) (hd : Window.Drives leaf v)
    (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q)
    (hq' : q ≤ Q) (hb : b ≤ Q) (hQ : 128 ≤ Q)
    (hn' : n ≤ 2^Q) (hm' : m ≤ 2^Q) (hN : 2*r.records n ≤ 2^Q)
    (hN₁ : 1 ≤ r.records n) (hN₂ : r.records n ≤ (2+3*C)*n)
    (hlarge : Bounds.cutoff (paletteBase g C c v) Q ≤ n)
    (hk : 2*k ≤ n) (hc : n ≤ c*k)
    (hu : Leaf.Interval (z.span r h n m q) t δ)
    (hδ : δ ≤ 1 / (2^24*((treeSize Q:ℝ)+2)^6))
    (hδ' : 32*δ ≤ outerStep (paletteBase g C c v Q) Q)
    (hu' : Height (treeBits g Q) t) (ht' : Height (treeBits g Q) δ) :
    let U := childRate g v
    let B := paletteBase g C c v
    AtDepth (Paired (donors n k hk))
      (Frame.ordered (Leaf.affine (generator (z.table r h n m g q)) t δ) 1)
      (segmentError (Bounds.allowance B U) Q (r.records n))
      (Bounds.space B g Q)
      ((n:ℝ)*Bounds.gates B U g (2+3*C) Q)
      (n*Bounds.gates B U g (2+3*C) Q) := by
  let U := childRate g v
  let B := paletteBase g C c v
  let N := total n r.Replica
  let S := 2*N/(B Q)
  obtain ⟨hN₀,hNP,_⟩ := packed_count r n
  have hN' : 2*N ≤ 2^Q := by unfold N; omega
  have hpos : 1 ≤ N := by unfold N; omega
  have hQ' : 4 ≤ Q := by omega
  have h₀ := Bounds.ample hQ' g U hlarge hN₀ (hNP.trans hN₂) hc
  obtain ⟨hR,hS,hs,_,hl⟩ := h₀
  have hpos' : 1 ≤ S := (Nat.le_add_left 1 _).trans hs
  obtain ⟨a,_,ha,hr⟩ := prepareLeaf hp z r h hn hm hg hq hq' hb hQ hn' hm' hN hu hδ hu' ht'
  let A := content z r h hn hm hg hq hu Q
  obtain ⟨f,hf,hf'⟩ := drive hd A hQ hq' hpos hN' hm' hpos'
    (Nat.div_le_self (2*N) (B Q)) hu.span (le_min_iff.mp hδ').2 ha hr
  obtain ⟨hB,hB',_⟩ := Bounds.base_bounds g (2+3*C) c U Q
  have hflow := z.flow r h g hn hm (by omega : 1 ≤ q)
  dsimp only
  simp only [Leaf.affine_ordered hflow.continuous hflow.skew,mul_one]
  exact deliver (B:=B) (U:=U) (C:=2+3*C) (S:=S) (packable z r h g hn hm hq) hu.left hu.right hu.span
    (replicaOrder r) (Leaf.Source.src r (rowBits Q)) (blankRecord m hg)
    hn hm hQ hq' hm' hB hB' hk le_rfl hS hl hs hR hN' hNP hN₁ hN₂ hδ' f hf hf'

end CoulombDynamics.Workspace.Borrow
