module

public import CoulombDynamics.Leaf.WindowAccess

/-!
# One circuit for every representable interval

The circuit is built once from the stage and the two rational inputs.
Its correctness is simultaneous over all coherent roster layouts.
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


open CoulombDynamics.Uniform
namespace Branch.WindowData
variable {R H t : ℕ} {u δ : ℝ} {h : 0 < r.beta}


structure Instance (z : FinalTime.Stage) (h : 0 < r.beta) (n m g q w d s R : ℕ)
    (u δ : ℝ) where
  branch : Branch z r n m g q w d s
  storage : WindowData R branch
  dest : Config n m g
  reach : branch.Moves h u δ dest

abbrev Port (z : FinalTime.Stage) (n m g q w d s R : ℕ) :=
  Ports (Window.Array w R m g) z n m q w d s

def width (H q b d s R w J : ℕ) :=
  driverWidth H q b d s R (headerCost R) (readCost H R q w) (writeCost H R q w) J

def cost (D H q b d s R w J : ℕ) :=
  driverCost D H q b d s R (headerCost R) (readCost H R q w) (writeCost H R q w) J

def Works (h : 0 < r.beta) (u δ : ℝ) {a : ℕ} (A : RawScheme (Port z n m g q w d s R) a) :=
  ∀ (B : Branch z r n m g q w d s) (D : WindowData R B) (y : Config n m g),
    B.Moves h u δ y → A.Displays s B.ticket.val (B.first (D.array B.config))
      (B.last h u δ (D.array y)) (B.answer h u δ).polar

def engine (z : FinalTime.Stage) (h : 0 < r.beta) (g : ℕ)
    (hs : Shape r n m q w d s H) (hw : 0 < w) (hr : r.records n ≤ 2^t)
    (hR : b+t+2 ≤ R) (hu : RationalWord H u) (hd : RationalWord H δ) :
    { A : RawScheme (Port z n m g q w d s R) (width H q b d s R w (bandsNeeded n m)) //
      (∀ mask, (A.protect.check s mask).budget ≤ cost
        (Fintype.card (Port z n m g q w d s R)) H q b d s R w (bandsNeeded n m)) ∧
      Works h u δ A } := by
  let X := Instance z h n m g q w d s R u δ
  have hc := access (X:=X) (B:=fun x => x.branch) (y:=fun x => x.dest)
    (fun x => x.storage) hw (fun x => x.reach) H
  obtain ⟨A,hA,he⟩ := hc.engine hs (fun x => x.reach) hr hR hu hd
  exact ⟨A,hA,fun B D y hy => he ⟨B,D,y,hy⟩⟩

end Branch.WindowData
end CoulombDynamics.Leaf
