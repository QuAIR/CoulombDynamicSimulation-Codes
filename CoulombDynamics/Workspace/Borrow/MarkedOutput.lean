module

public import CoulombDynamics.Workspace.Borrow.WalkOutput
public import CoulombDynamics.Workspace.Borrow.MarkedPiece
public import CoulombDynamics.Workspace.Borrow.BuiltListing
public import CoulombDynamics.Endpoints.Maker
public import CoulombDynamics.Workspace.Borrow.MarkedParts

/-!
# A labelled borrowed short stage as a function of its clock and sampled inputs

The compiler subdivides the stage using unnormalized integer fractions.
Its output contains a program, a producer for this exact program, and
the simultaneous error and cost proofs.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Model Matrix Execution CoulombDynamics.FinalTime CoulombDynamics.Partition
open CoulombDynamics.Frame (ScalarSample frameOrder)
open CoulombDynamics.Uniform (Fraction)
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1800000

variable {n m g Q q C c k b R B : ℕ}
    {T : ℝ} {p : Parameters} {leaf v : Overhead}

def marked_charged {v : ℕ} {A : Op n m g} {S : (Config n m g → ℂ) → Prop}
    (r E W G : Overhead) (C Q N : ℕ)
    (h : Execution.MarkedBuilt S A ((r Q:ℝ)*segmentError E Q N) (W Q)
        ((r Q:ℝ)*(n*G Q)) (r Q*(n*G Q)) n v) :
    Execution.MarkedBuilt S A (segmentError (charge r E W G) Q N)
      (Mode.borrowed.storage n*charge r E W G Q)
      ((n:ℝ)*charge r E W G Q) (Mode.borrowed.levels C n Q*charge r E W G Q) n v := by
  have h₁ : r Q*E Q ≤ charge r E W G Q :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)
  have h₂ : r Q*G Q ≤ charge r E W G Q :=
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)
  have h₃ : W Q ≤ charge r E W G Q := Nat.le_add_right _ _
  refine h.mono ?_ ?_ ?_ ?_ le_rfl le_rfl
  · rw [segmentError,segmentError,← mul_assoc,← mul_assoc,← Nat.cast_mul]
    gcongr
  · change W Q ≤ 1 * _
    rwa [one_mul]
  · rw [mul_left_comm,← Nat.cast_mul]
    gcongr
  change r Q*(n*G Q) ≤ n*_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ h₂

def marked_short (hp : Leaf.LabelWindowFactory leaf) (hd : Window.Addressed leaf v)
    (hv : Window.Driver.printBudget leaf (treeBits g Q) ≤ v (treeBits g Q))
    (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q)
    (hq' : q ≤ Q) (hb : b ≤ Q) (hQ : 128 ≤ Q)
    (hn' : n ≤ 2^Q) (hm' : m ≤ 2^Q) (hN : 2*r.records n ≤ 2^Q)
    (hN₁ : 1 ≤ r.records n) (hN₂ : r.records n ≤ (2+3*C)*n)
    (hlarge : Bounds.cutoff (paletteBase g C c v) Q ≤ n)
    (hk : 2*k ≤ n) (hc : n ≤ c*k) :
    let a := factor g C c v Q
    ∀ t δ : Fraction, Leaf.Interval (z.span r h n m q) t.value δ.value →
      δ.value ≤ 1/(Mode.borrowed.frequency treeFrequency Q n:ℝ) →
      t.Fits (clockBits treeFrequency Q) → δ.Fits (clockBits treeFrequency Q) →
      Execution.MarkedBuilt (Paired (donors n k hk))
        (Frame.ordered (Leaf.affine (generator (z.table r h n m g q)) t.value δ.value) 1)
        (segmentError (factor g C c v) Q (r.records n)) (Mode.borrowed.storage n * a)
        ((n:ℝ)*a) (Mode.borrowed.levels C n Q*a) n (generatedRate g C c v Q) := by
  intro a t δ hδ hshort hu ht
  let U := childRate g v
  let B := paletteBase g C c v
  let R := 32*B Q
  have hstep := tree_short hn (by omega : 4 ≤ Q) hshort
  have h₁ := hstep.1
  have h₂ := hstep.2.2
  have hB : 64 ≤ B Q := (Bounds.base_bounds g (2+3*C) c U Q).1
  have hR : R ≤ 2^Q := by
    have h₀ := (Bounds.large (by omega : 4 ≤ Q) hB hlarge (packed_count r n).1).2.2.2
    exact h₀.trans hn'
  have hr : 0 < R := by unfold R; omega
  have hsmall := (div_le_self hδ.span (by exact_mod_cast hr : (1:ℝ) ≤ R)).trans h₂
  have htime := subclock (by omega : 4 ≤ Q) hB h₁
  have hflow := z.flow r h g hn hm (by omega : 1 ≤ q)
  apply marked_charged (32*B) (Bounds.allowance B U) (Bounds.space B g)
    (Bounds.gates B U g (2+3*C)) C Q (r.records n)
  apply simulate_parts_marked (r:=streamRate B U g (2+3*C) Q) hflow (Sector.pairs _) hr
  intro i hi
  have hw := tree_fractions g hu ht hR hi.le
  have hu₀ := localStart_value hu ht R i
  have hd₀ := localGap_value δ R
  have hlocal : Leaf.Interval (z.span r h n m q)
      (localStart t δ R i).value (localGap δ R).value := by
    rw [hu₀,hd₀]
    exact subinterval hδ hi
  refine (marked_piece hp hd hv z r h hn hm hg hq hq' hb hQ hn' hm' hN hN₁ hN₂ hlarge hk hc
    hlocal (by rw [hd₀]; exact hsmall) (by rw [hd₀]; exact htime) hw.1 hw.2).mapTarget ?_
  rw [hu₀,hd₀]

end CoulombDynamics.Workspace.Borrow
