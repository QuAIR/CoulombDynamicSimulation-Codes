module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Body

/-!
# A uniform candidate circuit for represented inputs

This is the interface between cache storage and reversible
query execution. The raw circuit has fixed width and works for
every row of the semantic family simultaneously.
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
namespace Branch

variable {X : Type*} {D I : Type} {E : X → I → ℤ} {a H ℓ : ℕ}
  {B : X → Branch z r n m g q w d s} {v v' : X → Bits D}
  {u δ : ℝ} {h : 0 < r.beta} {y : X → Config n m g}

variable {c l R t : ℕ}

def endCost (H l s : ℕ) := l+1+Tape.writeCost (span H) 1 5+wordCost s 1

def driverWidth (H q b d s R a c l J : ℕ) :=
  Timer.width q (precision H) (Tape.readCost (span H) 1) (bodyCost H q b d s R a c J)
    (initCost H c) (endCost H l s) s

def driverCost (D H q b d s R a c l J : ℕ) :=
  Timer.budget D q (precision H) (Tape.readCost (span H) 1) (bodyCost H q b d s R a c J)
    (initCost H c) (endCost H l s) s

namespace Access
variable (ha : Access H R a c l B v v' y) (hs : Shape r n m q w d s H)
include ha hs

def output (hx : Input E B v)
    (hm : ∀ i, (B i).Moves h u δ (y i))
    (hv : Timer.Vectors E 1 (fun i => ((B i).answer h u δ).data))
    (hr : Tape.OnReel E 5 q (fun i =>
      ((B i).walk h u δ (B i).velocity (B i).packet.reel).address)) :
    Bus E (endCost H l s) (fun i => (B i).last h u δ (v' i)) := by
  have hv' : Timer.Vectors E 1 (fun i => (B i).focus.velocity (y i)) := by
    rw [← funext (fun i => (hm i).data)]
    exact hv
  have hh := ha.update hs hx hm hv'
  have ht := hx.address.update hs.tape hs.order hr
  refine Bus.join (Bus.join ?_ ?_) ?_
  · exact hh.mono (by unfold endCost; omega)
  · exact hx.clock.mono (by unfold endCost; omega)
  · exact Bus.mono ht (by unfold endCost; omega)

variable [Fintype D] [Execution.Address D] [DecidableEq D]

def engine (hm : ∀ i, (B i).Moves h u δ (y i))
    (hr : r.records n ≤ 2^t) (hw : b+t+2 ≤ R) (hu : RationalWord H u) (hd : RationalWord H δ) :
    { A : RawScheme (Ports D z n m q w d s)
        (driverWidth H q b d s R a c l (bandsNeeded n m)) //
      (∀ mask, (A.protect.check s mask).budget ≤
        driverCost (Fintype.card (Ports D z n m q w d s)) H q b d s R a c l (bandsNeeded n m)) ∧
      ∀ i, A.Displays s (B i).ticket.val ((B i).first (v i)) ((B i).last h u δ (v' i))
        ((B i).answer h u δ).polar } := by
  let x := fun i => (B i).first (v i)
  let P := fun i => (B i).packet.pattern
  have hx (j : ℕ) : Input (Timer.state x P j) B v := Input.of_bus (Timer.copy x P j)
  have hc := ha.script hs (hx q) h hr hw hu hd (Timer.timers x P)
  refine Timer.drive (x:=x) (P:=P) (v:=fun i => (B i).velocity) (r:=fun i => (B i).packet.reel)
    (Y:=fun i => (B i).last h u δ (v' i)) (ticket:=fun i => (B i).ticket.val)
    (u:=endCost H l s) (fun j => ((hx j).extracted hs).path)
    hs.timer hs.limit hc (fun i => Payload.legal _ _) (ha.init hs (hx q)) ?_ ?_ s
  · intro z'
    exact ha.output hs (Input.of_bus (Timer.originals _ _ _ _ _ z')) hm
      (Timer.velocities _ _ _ _ _ z') (Timer.addresses _ _ _ _ _ z')
  · intro z'
    have hx' := Input.of_bus (B:=B) (v:=v) (Timer.originals x P
      (fun i => (B i).walk h u δ) (fun i => (B i).velocity) (fun i => (B i).packet.reel) z')
    exact hx'.address.ticket.mono (by unfold endCost; omega)

end Access

end Branch
end CoulombDynamics.Leaf
