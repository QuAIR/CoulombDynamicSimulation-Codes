module

public import CoulombDynamics.Uniform.Stream.FieldAccess
public import CoulombDynamics.Workspace.Borrow.MarkedWindow

/-!
# Charging the labelled child of a borrowed window

The only change of type at this boundary substitutes the arithmetic
height into the driver's budget. Transport the full dispatch, including
the tagged instruction and the next cursor, across that equality.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Model CoulombDynamics.Partition CoulombDynamics.FinalTime
open CoulombDynamics.Partition.ColorWord Window.Driver Window.Driver.LocalLabels
open CoulombDynamics.Frame (ScalarSample)
open CoulombDynamics.Uniform (Fraction)
open scoped Classical
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 195000
set_option autoImplicit false

variable {n m g Q q S b k rate : ℕ} {leaf : Overhead}
    {σ : Type} [Fintype σ] {A : Payload n m g (rowBits Q) σ} {δ : ℝ}

def ColorMeter (leaf : Overhead) (hS : 1 ≤ S) (x : MarkedChild A S Q q rate δ) : Prop :=
  ∃ (fits : S ≤ 2*total n σ)
    (driver : Window.Driver leaf (total n σ) Q (q+1) (treeBits g Q) m g (rowBits Q))
    (source : Program.Labelled (leaf (treeBits g Q)) driver.table),
    Window.Ready A.system Q (q+1) (1/256) (32*δ) (Real.exp (-(Q:ℝ)/4)) driver.table ∧
    ∀ B rev j, HEq ((driver.marked (printBudget leaf) hS fits le_rfl source).port.ask B rev j)
      (x.marked.port.ask B rev j)

namespace ColorMeter

theorem reindexed {i j : ℕ} {hS : 1 ≤ S} (h : i = j) (y : MarkedChild A S Q q j δ)
    (hy : ColorMeter leaf hS y) : ColorMeter leaf hS (MarkedChild.reindex h y) := by
  cases h
  exact hy

theorem branch (hd : Window.Addressed leaf (printBudget leaf))
    (A : Payload n m g (rowBits Q) σ)
    (C : Window.Driver leaf (total n σ) Q (q+1) (treeBits g Q) m g (rowBits Q))
    (hS : 1 ≤ S) (hs : S ≤ 2*total n σ)
    (hδ : 0 ≤ δ) (hδ' : 32*δ ≤ step Q)
    (t : Program.Labelled (leaf (treeBits g Q)) C.table)
    (hp : Window.Ready A.system Q (q+1) (1/256) (32*δ)
        (Real.exp (-(Q:ℝ)/4)) C.table) :
    ColorMeter leaf hS (marked_branch hd (budget_le_printBudget leaf _) A C hS hs hδ hδ' t
      (C.marked (printBudget leaf) hS hs le_rfl t) hp) := by
  unfold marked_branch
  apply reindexed
  exact ⟨hs,C,t,hp,fun _ _ _ => HEq.rfl⟩

variable {hS : 1 ≤ S} {x : MarkedChild A S Q q rate δ} (a : ColorMeter leaf hS x)

/-- A charged request includes the exact reply, the cost of replaying
the actual path and the cost of reconstructing the local tables. -/
def Charged (leaf : Overhead) (hS : 1 ≤ S) (x : MarkedChild A S Q q rate δ)
    (b B : ℕ) (rev : Bool) (j limit : ℕ) :=
  let u := printBudget leaf
  let N := total n σ
  ∃ (c : Window.Driver leaf N Q (q+1) (treeBits g Q) m g (rowBits Q))
    (t : Program.Labelled (leaf (treeBits g Q)) c.table),
    let f := c.labels u le_rfl t
    HEq (f.relay u hS b B rev j) (x.marked.port.ask B rev j) ∧
    f.charge u hS b B rev j +
      regeneration N Q (q+1) (rowBits Q) (c.requestWords u S b B rev j).length +
      Uncached.extra N Q (q+1) (rowBits Q) (treeBits g Q) (c.requestPath S B rev j) +
      Nat.clog 2 (B+1) ≤ limit

include a in
theorem request (cursor : Overhead) (hb : b ≤ cursor (treeBits g Q)) (B : ℕ)
    (hB : Nat.clog 2 (B+1) ≤ cursor (treeBits g Q)) (rev : Bool) (hk : k < 2^b) :
    Charged leaf hS x b B rev k (Uncached.outerRate leaf cursor (treeBits g Q)) := by
  obtain ⟨hs,c,t,_,ha⟩ := a
  obtain ⟨he,hc⟩ := Uncached.transfer c hS hs t cursor hb B hB rev hk
  refine ⟨c,t,?_,hc⟩
  exact HEq.trans (heq_of_eq he) (ha B rev k)

include a in
theorem request_J (cursor : Overhead) (hb : b ≤ cursor (treeBits g Q)) (B : ℕ)
    (hB : Nat.clog 2 (B+1) ≤ cursor (treeBits g Q)) (rev : Bool) (hk : k < 2^b)
    {L J : ℕ} (C d : ℕ) (hL : L ≤ J+3) (hQ : Q = resolution C d L) :
    Charged leaf hS x b B rev k (Uniform.Field.problemRate (Uncached.outerRate leaf cursor)
      (treeBits g) C d J) := by
  obtain ⟨c,t,he,hc⟩ := a.request cursor hb B hB rev hk
  exact ⟨c,t,he,hc.trans (Uniform.Field.problem_le (Uncached.outerRate leaf cursor) (treeBits g) C d
    (H:=treeBits g Q) hL (by rw [hQ]))⟩

/-- The same child used by `marked_piece`, with the production budget.
The factory and clock words remain arbitrary. -/
theorem window {p : Parameters} {T : ℝ} {t s : Fraction}
    (hp : Leaf.LabelWindowFactory leaf) (hd : Window.Addressed leaf (printBudget leaf))
    (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q)
    (hq' : q ≤ Q) (hb : b ≤ Q) (hQ : 128 ≤ Q)
    (hn' : n ≤ 2^Q) (hm' : m ≤ 2^Q) (hN : 2*r.records n ≤ 2^Q)
    (hS : 1 ≤ S) (hs : S ≤ 2*total n r.Replica)
    (hu : Leaf.Interval (z.span r h n m q) t.value s.value)
    (hδ : s.value ≤ 1 / (2^24*((treeSize Q:ℝ)+2)^6))
    (hδ' : 32*s.value ≤ step Q)
    (hu' : t.Fits (treeBits g Q)) (ht' : s.Fits (treeBits g Q)) :
    ColorMeter leaf hS (marked_window hp hd le_rfl z r h hn hm hg hq hq' hb hQ hn' hm'
      hN hS hs hu hδ hδ' hu' ht') := by
  dsimp only [marked_window]
  exact branch hd _ _ hS hs hu.span hδ' _ _

end ColorMeter
end CoulombDynamics.Workspace.Borrow

namespace CoulombDynamics.Workspace.Borrow.ColorMeter

open Execution CoulombDynamics.Partition CoulombDynamics.FinalTime
open Window.Driver Window.Driver.LocalLabels CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 195000

def cursorWidth (t y : Overhead) := (t+1+(y+4))*(y+1)+1

/-- A parent walk with exponentially many rows and polynomial rate and
depth supplies both word bounds automatically, in either direction. -/
theorem embedded {n m g Q q S k rate M R d : ℕ} {leaf : Overhead} {σ : Type}
    [Fintype σ] {A : Payload n m g (rowBits Q) σ} {δ : ℝ} {hS : 1 ≤ S}
    {x : MarkedChild A S Q q rate δ} (a : ColorMeter leaf hS x)
    (t y : Overhead) (hM : M ≤ 2^t (treeBits g Q))
    (hR : R ≤ y (treeBits g Q)) (hd : d ≤ y (treeBits g Q))
    (rev : Bool) (hk : k < 2^Walk.cursorBits M R d) :
    Charged leaf hS x (Walk.cursorBits M R d) (Walk.radix M R) rev k
      (Uncached.outerRate leaf (cursorWidth t y) (treeBits g Q)) := by
  let H := treeBits g Q
  let z := t H+1+(y H+4)
  have hz : Walk.digitBits M R ≤ z :=
    (Walk.digitBits_linear hM).trans (Nat.add_le_add_left (Nat.add_le_add_right hR 4) _)
  have hb : Walk.cursorBits M R d ≤ z*(y H+1)+1 :=
    (Nat.mul_le_mul hz (Nat.succ_le_succ hd)).trans (Nat.le_succ _)
  have ht : Walk.digitBits M R < z*(y H+1)+1 :=
    Nat.lt_succ_of_le (hz.trans (Nat.le_mul_of_pos_right z (Nat.succ_pos _)))
  have hB : Walk.radix M R + 1 ≤ 2^(z*(y H+1)+1) :=
    Nat.pow_lt_pow_right (by decide) ht
  exact a.request (cursorWidth t y) hb (Walk.radix M R) (Nat.clog_le_of_le_pow hB) rev hk

end CoulombDynamics.Workspace.Borrow.ColorMeter
