module

public import CoulombDynamics.Workspace.Borrow.Output
public import CoulombDynamics.Workspace.Borrow.WalkPiece
public import CoulombDynamics.Endpoints.Generated

/-!
# Joint gate, depth, space and stream bounds for a physical short step

Each piece uses the same fixed controller layout, independently of its
clock offset. The stream and physical error concern the same program.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Model Matrix Execution CoulombDynamics.FinalTime CoulombDynamics.Partition
open CoulombDynamics.Frame (ScalarSample frameOrder)
open CoulombDynamics.Uniform (Height)
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1800000

variable {n m g Q q C c k b R B : ℕ}
    {T t δ : ℝ} {p : Parameters} {leaf v : Overhead}

def generatedRate (g C c : ℕ) (v : Overhead) : Overhead :=
  let B := paletteBase g C c v
  let W := streamRate B (childRate g v) g (2+3*C)
  32*B*W + 1 + W + 1

theorem walk_charged {v : ℕ} {A : Op n m g} {S : (Config n m g → ℂ) → Prop}
    (r E W G : Overhead) (C Q N : ℕ)
    (h : Scheduled S A ((r Q:ℝ)*segmentError E Q N) (W Q)
        ((r Q:ℝ)*(n*G Q)) (r Q*(n*G Q)) n v) :
    Scheduled S A (segmentError (charge r E W G) Q N)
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

theorem walk_short (hp : Leaf.PrintWindow leaf) (hd : Window.Printed leaf v)
    (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q)
    (hq' : q ≤ Q) (hb : b ≤ Q) (hQ : 128 ≤ Q)
    (hn' : n ≤ 2^Q) (hm' : m ≤ 2^Q) (hN : 2*r.records n ≤ 2^Q)
    (hN₁ : 1 ≤ r.records n) (hN₂ : r.records n ≤ (2+3*C)*n)
    (hlarge : Bounds.cutoff (paletteBase g C c v) Q ≤ n)
    (hk : 2*k ≤ n) (hc : n ≤ c*k) :
    let a := factor g C c v Q
    ∀ t δ : ℝ, Leaf.Interval (z.span r h n m q) t δ →
      δ ≤ 1/(Mode.borrowed.frequency treeFrequency Q n:ℝ) →
      Height (clockBits treeFrequency Q) t → Height (clockBits treeFrequency Q) δ →
      Scheduled (Paired (donors n k hk))
        (Frame.ordered (Leaf.affine (generator (z.table r h n m g q)) t δ) 1)
        (segmentError (factor g C c v) Q (r.records n)) (Mode.borrowed.storage n * a)
        ((n:ℝ)*a) (Mode.borrowed.levels C n Q*a) n (generatedRate g C c v Q) := by
  intro a t δ hδ hshort hu ht
  let U := childRate g v
  let B := paletteBase g C c v
  let R := 32*B Q
  obtain ⟨h₁,_,h₂⟩ := tree_short hn (by omega : 4 ≤ Q) hshort
  have hB : 64 ≤ B Q := (Bounds.base_bounds g (2+3*C) c U Q).1
  have hR : R ≤ 2^Q := by
    have h₀ := (Bounds.large (by omega : 4 ≤ Q) hB hlarge (packed_count r n).1).2.2.2
    exact h₀.trans hn'
  have hr : 0 < R := by unfold R; omega
  have hsmall := (div_le_self hδ.span (by exact_mod_cast hr : (1:ℝ) ≤ R)).trans h₂
  have htime := subclock (by omega : 4 ≤ Q) hB h₁
  have hflow := z.flow r h g hn hm (by omega : 1 ≤ q)
  apply walk_charged (32*B) (Bounds.allowance B U) (Bounds.space B g)
    (Bounds.gates B U g (2+3*C)) C Q (r.records n)
  apply simulate_parts_walk (r:=streamRate B U g (2+3*C) Q) hflow (Sector.pairs _) hr
  intro i hi
  obtain ⟨hu',ht'⟩ := tree_heights (g:=g) hu ht hR hi.le
  exact walk_piece hp hd z r h hn hm hg hq hq' hb hQ hn' hm' hN hN₁ hN₂ hlarge hk hc
    (subinterval hδ hi) hsmall htime hu' ht'

theorem generated_borrowed (hp : Leaf.PrintWindow leaf) (hd : Window.Printed leaf v)
    (hg : 1 ≤ g) (C c : ℕ) :
    ∃ b s t : Overhead, GeneratedBorrowed g C c treeFrequency b s t := by
  refine ⟨factor g C c v,Bounds.cutoff (paletteBase g C c v),generatedRate g C c v,?_⟩
  intro n m p T ε hi Q a ht hs k hc hk r h z _
  obtain ⟨hn,hm,hN⟩ := hi.indices r ht
  obtain ⟨h₀,h₁⟩ := r.records_bounds hi.electrons hi.admissible
  exact walk_short hp hd z r h hi.electrons hi.cutoff hg (by unfold frameOrder; omega)
    ht.order ht.bits ht.ge hn hm hN (by omega) h₁ hs hk hc

end CoulombDynamics.Workspace.Borrow
