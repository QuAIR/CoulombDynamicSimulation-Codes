module

public import CoulombDynamics.Execution.Source
public import CoulombDynamics.Workspace.Borrow.Loss
public import CoulombDynamics.Endpoints.TreeParameters
public import CoulombDynamics.Endpoints.PackedDensity
public import CoulombDynamics.Uniform.SourceIndex
public import CoulombDynamics.Partition.CatalogSolver
public import CoulombDynamics.Partition.Instances

/-!
# Physical interval instantiation of the paired child contract

The leaf solver receives a fixed sample, clock interval and gate
precision. Its catalog is the paired one with the exact source order
and a factor of 1/32 in the packed generator.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Model Execution Matrix CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open CoulombDynamics.Frame (GeneratorTable Label ScalarSample)
open CoulombDynamics.Uniform (Height replicaOrder)
open CoulombDynamics.FinalTime
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 250000

variable {n m g b q Q S : ℕ} {p : Parameters} {T u δ : ℝ} {leaf v : Overhead} {σ : Type}
    (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q)

def pairedCatalog (σ : Type) (hn : 1 ≤ n) : Leaf.Catalog (Label n σ) (Packed n σ) where
  pack := (consecutive n σ).label
  side := (consecutive n σ).side
  decode := (consecutive n σ).decode
  correct := (consecutive n σ).decode_iff
  fallback := .inl ⟨0,hn⟩

def blankRecord (m : ℕ) (hg : 1 ≤ g) : Record m g := (fun _ => 0,⟨0,hg⟩)

theorem packable (g : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 32 ≤ q) :
    Packable q (z.span r h n m q) (z.table r h n m g q) :=
  ⟨z.densePacked r h g hn hm (by omega), z.equivariant r h n m g q⟩

def content (hu : Leaf.Interval (z.span r h n m q) u δ) (Q : ℕ) :
    Payload n m g (rowBits Q) r.Replica :=
  ((packable z r h g hn hm hq).shift hu.left hu.right).data (replicaOrder r)
    (Leaf.Source.src r (rowBits Q)) (blankRecord m hg)

theorem packed_count (n : ℕ) :
    n ≤ 2*total n r.Replica ∧ total n r.Replica ≤ r.records n ∧ r.records n ≤ 2*total n r.Replica := by
  have h₁ : total n r.Replica ≤ r.records n := (consecutive n r.Replica).count
  have h₂ : r.records n ≤ 2*total n r.Replica := (consecutive n r.Replica).double
  exact ⟨by simp [total,Packed,Frame.Label]; omega,h₁,h₂⟩

theorem clock_eq (hu : Leaf.Interval (z.span r h n m q) u δ) (Q : ℕ)
    (s : Edge (Packed n r.Replica)) (t : ℝ) :
    (content z r h hn hm hg hq hu Q).G s t = (1/32:ℝ) •
      Leaf.cluster (pairedCatalog r.Replica hn).pack s.val (z.table r h n m g q) (u+(1/32)*t) := by
  rw [show (1/32:ℝ)*t = t/32 by ring]
  rfl

variable {z r h hn hm hg hq}

theorem prepareLeaf (hp : Leaf.PrintWindow leaf)
    (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q)
    (hq' : q ≤ Q) (hb : b ≤ Q) (hQ : 128 ≤ Q)
    (hn' : n ≤ 2^Q) (hm' : m ≤ 2^Q) (hN : 2*r.records n ≤ 2^Q)
    (hu : Leaf.Interval (z.span r h n m q) u δ)
    (hd : δ ≤ 1 / (2^24*((treeSize Q:ℝ)+2)^6))
    (hu' : Height (treeBits g Q) u) (hd' : Height (treeBits g Q) δ) :
    ∃ a : Program (Window.LeafBus Q (rowBits Q) m g ⊕ Fin (leaf (treeBits g Q))),
      Program.Printable (leaf (treeBits g Q)) a ∧ a.length ≤ leaf (treeBits g Q) ∧
      Window.Ready (content z r h hn hm hg hq hu Q).system Q (q+1) (1/256) (32*δ)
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
  let A := content z r h hn hm hg hq hu Q
  have hcount := (packed_count r n).2.1
  have hw' : 2*total n r.Replica < 2^rowBits Q :=
    (show 2*total n r.Replica ≤ 2^Q by omega).trans_lt
      (pow_lt_pow_right₀ (by decide) (by change Q < 2*Q+2; omega))
  refine ⟨Code.compile c,hsrc.compile,(Code.length_compile _).le.trans hc,?_⟩
  exact hc' (pairedCatalog r.Replica hn) (packedIndex n (replicaOrder r)) (blankRecord m hg)
    A.smooth A.recorded (speed:=1/32) (τ:=32*δ) (by omega) hw'
    (clock_eq z r h hn hm hg hq hu Q) (by ring)

def childRate (g : ℕ) (v : Overhead) := v.subst (treeBits g)

/-- Instantiating a window with a concrete packed type can change the
decision procedure for membership in the range of the requested span. -/
theorem cast_error {W α : Type} [Fintype W] {p : Program W}
    {i j : DecidableEq W} {a b : Fintype α} {c d : DecidableEq α}
    {e : α ↪ Bits W} {A : Matrix α α ℂ} {ε : ℝ}
    (h : letI : DecidableEq W := i
         letI : Fintype α := a
         letI : DecidableEq α := c
         ‖Program.eval p * encode e - encode e * A‖ ≤ ε) :
    letI : DecidableEq W := j
    letI : Fintype α := b
    letI : DecidableEq α := d
    ‖Program.eval p * encode e - encode e * A‖ ≤ ε := by
  cases Subsingleton.elim a b
  cases Subsingleton.elim i j
  cases Subsingleton.elim c d
  exact h

set_option maxHeartbeats 50000 in
theorem driveCore {H w : ℕ} (hd : Window.Drives leaf v) [Fintype σ] (A : Payload n m g w σ)
    (hQ : 128 ≤ Q) (hq : q ≤ Q)
    (hN : 1 ≤ total n σ) (hN' : 2*total n σ ≤ 2^Q)
    (hm : m ≤ 2^H) (hg : g ≤ 2^H) (he : Q+1 ≤ w) (hw : w ≤ H)
    (hS : 1 ≤ S) (hS' : S ≤ 2*total n σ)
    (hδ : 0 ≤ δ) (hδ' : 32*δ ≤ step Q)
    {a : Program (Window.LeafBus Q w m g ⊕ Fin (leaf H))}
    (hl : a.length ≤ leaf H)
    (hp : Window.Ready A.system Q (q+1) (1/256) (32*δ) (Real.exp (-(Q:ℝ)/4)) a) :
    ∃ f : Program (Window.Array S w m g ⊕ Fin (S*v H)),
      f.length ≤ S*v H ∧ A.Runs f Q (q+1) (1/256) (32*δ)
        ((v H:ℝ)*(total n σ:ℝ)^2*Real.exp (-(Q:ℝ)/4)) := by
  obtain ⟨c,hc,_,hz,hr⟩ := hd (S:=S) (P:=q+1) (m:=m) (g:=g) (w:=w) (H:=H)
    hQ he hw hN hN' hS hS' hm hg (by omega) (by omega) a hl (Instances.sends hp.idle)
  refine ⟨c,hc,by positivity,Instances.sends hz,?_⟩
  intro p hvalid hs
  exact cast_error (hr A.system (ξ:=1/256) (T:=32*δ) (by norm_num)
    le_rfl (by positivity) hδ' hp p hvalid hs)

theorem drive (hd : Window.Drives leaf v) [Fintype σ] (A : Payload n m g (rowBits Q) σ)
    (hQ : 128 ≤ Q) (hq : q ≤ Q)
    (hN : 1 ≤ total n σ) (hN' : 2*total n σ ≤ 2^Q) (hm : m ≤ 2^Q)
    (hS : 1 ≤ S) (hS' : S ≤ 2*total n σ)
    (hδ : 0 ≤ δ) (hδ' : 32*δ ≤ step Q)
    {a : Program (Window.LeafBus Q (rowBits Q) m g ⊕ Fin (leaf (treeBits g Q)))}
    (hl : a.length ≤ leaf (treeBits g Q))
    (hp : Window.Ready A.system Q (q+1) (1/256) (32*δ) (Real.exp (-(Q:ℝ)/4)) a) :
    ∃ f : Program (Window.Array S (rowBits Q) m g ⊕ Fin (S*childRate g v Q)),
      f.length ≤ S*childRate g v Q ∧
      A.Runs f Q (q+1) (1/256) (32*δ) (Bounds.tolerance (childRate g v) Q (total n σ)) := by
  obtain ⟨hx,hg,_,hw,_⟩ := treeBits_big g Q
  have he : Q+1 ≤ rowBits Q := by change _ ≤ 2*Q+2; omega
  unfold Bounds.tolerance childRate
  rw [Overhead.subst_apply]
  exact driveCore hd A hQ hq hN hN' (hm.trans (Nat.pow_le_pow_right (by decide) hx))
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hg)) he hw
    hS hS' hδ hδ' hl hp

end CoulombDynamics.Workspace.Borrow
