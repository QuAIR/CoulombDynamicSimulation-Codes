module

public import CoulombDynamics.Leaf.LabelFactory
public import CoulombDynamics.Workspace.Borrow.RestoreSource

/-!
# A reusable source column for the labelled scan

One prefix sum per original charge slot suffices. An outer controller
can pass a single prepared bank to every subinterval, and recover the
original coarse-charge column after the last call.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Model CoulombDynamics.Frame
open CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor.Overlay

structure BankScanFactory (P : Overhead) where
  build : ∀ {n m g q b Q G H L : ℕ} {p : Parameters} {T : ℝ}
    (z : FinalTime.Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (y : Bank p.sources), y = slots r L → 2*r.records n ≤ 2^L →
    1 ≤ n → 1 ≤ m → 1 ≤ g → 32 ≤ q → q ≤ G → m ≤ 2^G →
    G ≤ H → b ≤ H → Q ≤ H → n ≤ 2^H → g ≤ 2^H → r.records n ≤ 2^H →
    ∀ u δ : Uniform.Fraction, Interval (z.span r h n m q) u.value δ.value →
      δ.value ≤ 1 / ((r.records n : ℝ)*2^24*((G:ℝ)+2)^5) →
      u.Fits H → δ.Fits H → LabelScanResult P n m g q Q H z r h u δ

theorem bankWidth {a w : ℕ} (ha : a ≤ 2^w) : 2*a ≤ 2^(w+1) := by
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_right _ ha

def BankScanFactory.labelScanFactory {P : Overhead} (f : BankScanFactory P) :
    LabelScanFactory P := by
  refine ⟨?_⟩
  intro n m g q b Q G H p T z r h hn hm hg hq hG hm' hH hb hQ hn' hg' hr u δ hi hd hu ht
  exact f.build z r h (slots r (H+1)) rfl (bankWidth hr) hn hm hg hq hG hm' hH hb hQ
    hn' hg' hr u δ hi hd hu ht

end CoulombDynamics.Leaf
