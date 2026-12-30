module

public import CoulombDynamics.Workspace.Borrow.Piece

/-!
# The short-step theorem for the borrowed-workspace construction

The clock is first divided into 32 times the base palette size. The
finite-size crossover, residual budget and per-particle gate factor are all
polynomials in the same external precision parameter. Only the specified
pairs are required to have negative swap eigenvalue.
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

def charge (r E W G : Overhead) : Overhead := W+r*(E+G)

def factor (g C c : ℕ) (v : Overhead) : Overhead :=
  let B := paletteBase g C c v
  let U := childRate g v
  charge (32*B) (Bounds.allowance B U) (Bounds.space B g) (Bounds.gates B U g (2+3*C))

theorem charged {A : Op n m g} {S : (Config n m g → ℂ) → Prop}
    (r E W G : Overhead) (C Q N : ℕ)
    (h : AtDepth S A ((r Q:ℝ)*segmentError E Q N) (W Q)
        ((r Q:ℝ)*(n*G Q)) (r Q*(n*G Q))) :
    AtDepth S A (segmentError (charge r E W G) Q N)
      (Mode.borrowed.storage n*charge r E W G Q)
      ((n:ℝ)*charge r E W G Q) (Mode.borrowed.levels C n Q*charge r E W G Q) := by
  have h₁ : r Q*E Q ≤ charge r E W G Q :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)
  have h₂ : r Q*G Q ≤ charge r E W G Q :=
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)
  have h₃ : W Q ≤ charge r E W G Q := Nat.le_add_right _ _
  refine h.mono ?_ ?_ ?_ ?_
  · rw [segmentError,segmentError,← mul_assoc,← mul_assoc,← Nat.cast_mul]
    gcongr
  · change W Q ≤ 1 * _
    rwa [one_mul]
  · rw [mul_left_comm,← Nat.cast_mul]
    gcongr
  change r Q*(n*G Q) ≤ n*_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ h₂

theorem subclock (hQ : 4 ≤ Q) (hB : 64 ≤ B)
    (hδ : δ ≤ 1/(393216*(Q:ℝ)^2)) :
    32*(δ/((32*B:ℕ):ℝ)) ≤ outerStep B Q := by
  have hb : (0:ℝ) < B := by positivity
  apply le_trans _ (outerStep_lower hQ hB)
  calc
    _ = δ / B := by push_cast; field_simp
    _ ≤ (1/(393216*(Q:ℝ)^2))/B := div_le_div_of_nonneg_right hδ hb.le
    _ = _ := by rw [div_div]; congr 1; ring

theorem localStep (hp : Leaf.PrintWindow leaf) (hd : Window.Drives leaf v)
    (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q)
    (hq' : q ≤ Q) (hb : b ≤ Q) (hQ : 128 ≤ Q)
    (hn' : n ≤ 2^Q) (hm' : m ≤ 2^Q) (hN : 2*r.records n ≤ 2^Q)
    (hN₁ : 1 ≤ r.records n) (hN₂ : r.records n ≤ (2+3*C)*n)
    (hlarge : Bounds.cutoff (paletteBase g C c v) Q ≤ n)
    (hk : 2*k ≤ n) (hc : n ≤ c*k) :
    z.localStep r h q C Q (m:=m) (g:=g) (Paired (donors n k hk)) .borrowed
      treeFrequency (factor g C c v) := by
  intro t δ hδ hshort hu ht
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
  apply charged (32*B) (Bounds.allowance B U) (Bounds.space B g)
    (Bounds.gates B U g (2+3*C)) C Q (r.records n)
  apply simulate_parts hflow (Sector.pairs _) hr
  intro i hi
  obtain ⟨hu',ht'⟩ := tree_heights (g:=g) hu ht hR hi.le
  exact piece hp hd z r h hn hm hg hq hq' hb hQ hn' hm' hN hN₁ hN₂ hlarge hk hc
    (subinterval hδ hi) hsmall htime hu' ht'

theorem borrowed_steps (hp : Leaf.PrintWindow leaf) (hd : Window.Drives leaf v)
    (hg : 1 ≤ g) (C c : ℕ) :
    ∃ b s : Overhead, BorrowedSteps g C c treeFrequency b s := by
  refine ⟨factor g C c v,Bounds.cutoff (paletteBase g C c v),?_⟩
  intro n m p T ε hi Q a ht hs k hc hk r h z _
  obtain ⟨hn,hm,hN⟩ := hi.indices r ht
  obtain ⟨h₀,h₁⟩ := r.records_bounds hi.electrons hi.admissible
  exact localStep hp hd z r h hi.electrons hi.cutoff hg (by unfold frameOrder; omega)
    ht.order ht.bits ht.ge hn hm hN (by omega) h₁ hs hk hc

end CoulombDynamics.Workspace.Borrow
