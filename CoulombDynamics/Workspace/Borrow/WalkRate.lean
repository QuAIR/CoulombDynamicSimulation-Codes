module

public import CoulombDynamics.Workspace.Borrow.TopWalk
public import CoulombDynamics.Workspace.Borrow.Scale

/-!
# Polynomial budget of the paired stream

The leaf bound and per-record visit bound depend only on the precision
parameters and on a per-window-row bound for the child controller.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Passes

open Execution Overhead Bounds CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
set_option maxHeartbeats 900000

namespace Rates

def slide (m w d : Overhead) :=
  w * (2*(2*m+2)+((3*d+2)+(3*d+2)+1)*5+2)+1

def cross (w c : Overhead) :=
  3*(2*slide (mid w) w c + 2*(4*mid w+2+15*c+2)+3)+2

def divide (m w c : Overhead) :=
  (w+1)*(2*(2*(tick m (w+1)+2)+1)+cross w c+2)+1

def cycle (B m w c : Overhead) :=
  2*((B+1)*(tick m w+2)+slide 1 w c+1) +
    (2*divide m w c+((4*m+2+5*c)+2)+2)+2

def setup (B t l w c : Overhead) :=
  (B*cycle B t w (13+17*w)+1) + (13+17*w+1)*((4*l+2+5)+2) + 1 +
    (3+1)*((4*row+2+5*(3*c))+2)+1

def color (B U C c : Overhead) :=
  let x := 2*setup B (Bounds.scan B) (header B) words c+U+2
  let y := 2*divide (Bounds.scan B) words (2*c) + (2*((125*c^2+86*c+4)+2)+x+2)+2
  2*(peaks B*((C+1)*(tick test words+2))+1)+y+2

end Rates

def budget (B U : Overhead) (g C : ℕ) : Overhead :=
  let p := nodes*(peaks B*Rates.color B U (const C) (fields g)+1)+1
  let t := p+(25*(nodes+1)+1)+1
  (26*(keys*digitsBound+nodes)+86)+2*t+t+10

variable {B U : Overhead} {Q q m g : ℕ}

theorem budget_eq (B U : Overhead) (g C Q : ℕ) :
    budget B U g C Q = runRate (keys Q*digitsBound Q) (nodes Q) (peaks B Q)
      (colorRate C (B Q) (peaks B Q) (words Q) (fields g Q) (test Q) (Bounds.scan B Q)
        (header B Q) (U Q)) := rfl

theorem partition_mono {x y c d : ℕ} (h : x ≤ y) (hc : c ≤ d) (w : ℕ) :
    Routing.Passes.partitionRate x w c ≤ Routing.Passes.partitionRate y w d := by
  unfold Routing.Passes.partitionRate Routing.Passes.mergeRate Routing.Passes.captureRate
    Routing.Passes.countRate Routing.Passes.crossRate Routing.Passes.reversalRate
    Routing.Passes.shiftRate Routing.Passes.stripRate Routing.Passes.activate
    Routing.Passes.glideRate Routing.tickCost
  gcongr

theorem color_mono {t t' c c' l l' x x' M M' : ℕ}
    (ht : t ≤ t') (hc : c ≤ c') (hl : l ≤ l') (hx : x ≤ x') (hM : M ≤ M')
    (C B w r : ℕ) : colorRate C B M w c x t l r ≤ colorRate C B M' w c' x' t' l' r := by
  have h₁ := partition_mono ht (Nat.mul_le_mul_left 2 hc) w
  have h₂ := partition_mono ht (le_refl (13+17*w)) w
  unfold colorRate meterRate scoreRate callRate donorRate Loader.invokeRate Loader.loaderRate
    Loader.patchRate Loader.fillRate Block.streamRate Block.insertRate Block.alignRate
    Block.compactRate Block.paintRate Routing.Passes.shiftRate Routing.Passes.activate
    Routing.Passes.glideRate Routing.Passes.countRate Routing.tickCost
  gcongr

theorem run_mono {c c' k k' M M' r r' : ℕ} (hc : c ≤ c') (hk : k ≤ k') (hM : M ≤ M')
    (hr : r ≤ r') : runRate c k M r ≤ runRate c' k' M' r' := by
  simp only [runRate,signalRate,Uniform.Walk.recoverRate,paletteRate]
  gcongr

theorem price_le (hQ : 4 ≤ Q) (hB : 64 ≤ B Q) (hq : q ≤ Q) (hm : m ≤ 2^Q)
    (g C : ℕ) (U : Overhead) :
    price (binary Q) Q q (B Q) (words Q) m g C (U Q) ≤ budget B U g C Q := by
  rw [budget_eq]
  have hM := peaks_le hQ hB
  exact run_mono
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hq)) (digits_le Q))
    (innerCount_bounds hQ).2 hM
    (color_mono (scan_le hQ hB hq) (fields_le hm g) (header_le hQ hB)
      (test_le hq) hM _ _ _ _)

end CoulombDynamics.Workspace.Borrow.Passes
