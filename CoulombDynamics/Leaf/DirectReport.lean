module

public import CoulombDynamics.Leaf.DirectImage

/-!
# The loaded circuit implements the physical estimates

After a simulated move the emitted shell address retains its original
roster draw. Every row outside that draw is unchanged. Thus the forward
and reversed layouts have exactly matching spectator values.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}



namespace Direct

variable {H R : ℕ} {u δ : ℝ} {h : 0 < r.beta}

namespace Guide
variable (c : Guide z r n m q s R)

variable (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 32 ≤ q)
  (hi : Interval (z.span r h n m q) u δ)
  (ha : δ * Rates.rate z (r.records n) m q ≤ 1/2)
  {a : ℕ} {A : RawScheme (Port z r n m g q d s R) a}
set_option maxHeartbeats 800000

def family (g : ℕ) :=
  (Rates.family (g:=g) z r h (table n r) (roster n r) hn hm hq
    (f:=1) (by omega) (w:=r.records n) le_rfl).retime hi ha

theorem reports (hs : 8 ≤ s) (hA : Works h u δ A) (i : Fin (2^d)) :
    (A.expanded (c.tap g d)).Reports s q
      ((family hn hm hq hi ha g).select _ (unit_mesh_mem i.isLt)).path (c.image g i) := by
  intro x v
  let t := i.val * Grid.mesh 1 d
  let a₀ := deliver z r h (table n r) (roster n r) s 1 u δ t x v
  obtain ⟨y,hy,hv,he⟩ := deliver_correct z r h (table n r) (roster n r) hn hm hq
    (by omega : 1*r.records n ≤ 8*r.records n) le_rfl hs hi ha (unit_mesh_mem i.isLt) x v
  refine ⟨(y,a₀.address),a₀.polar,he,?_⟩
  intro j
  apply RawScheme.Displays.expanded
  · rw [project,project]
    exact hA ⟨x,i,j,v,y,hy,hv⟩
  · exact c.outside x i j v hy rfl

end Guide
end Direct
end CoulombDynamics.Leaf
