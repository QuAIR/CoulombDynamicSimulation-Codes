module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.TagConstants
public import CoulombDynamics.Leaf.DirectAccess

/-!
# Generating the path engine from an indexed count

The prepared column supplies the scale, the bare divisor and the
count component of the input bus. The timer and the reversible
circuit constructor are shared with window execution.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Model CoulombDynamics.Frame
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}

open CoulombDynamics.Uniform
namespace Branch.Access

variable {X : Type*} {D I : Type} {E : X → I → ℤ} {a H : ℕ}
  {B : X → Branch z r n m g q w d s} {v v' : X → Bits D}
  {u δ : ℝ} {h : 0 < r.beta} {y : X → Config n m g}
  {c l R t : ℕ}
variable (ha : Access H R a c l B v v' y) (hs : Shape r n m q w d s H)
  (idx : Direct.RecordCount r n)
include ha hs idx

def bankSurvey (hx : Input E B v) (h : 0 < r.beta)
    (hr : r.records n ≤ 2^t) (hw : b+t+2 ≤ R) :
    Walk.Survey E m (span H) (argCost H q b d R a c)
      (fun i => (B i).packet.pattern) (r.box h) (fun i => (B i).focus.marker r.table)
      (fun _ => r.kappa)
      (fun _ => chosenScale (recordCount n r.Replica) m (bandsNeeded n m) q) := by
  have hm := Payload.marked (ha.loaded hs hx).header hr hw
  exact ⟨hs.grid,hm.mono (by unfold argCost; omega),
    (hs.box h E).mono (by unfold argCost; omega),(hs.kappa E).mono (by unfold argCost; omega),
    (idx.scale hs E).mono (by unfold argCost; omega),
    (hx.extracted hs).path.mono (by unfold argCost; omega),bandsNeeded_pos _ _⟩

def bankScript (hx : Input E B v) (h : 0 < r.beta)
    (hr : r.records n ≤ 2^t) (hw : b+t+2 ≤ R)
    (hu : RationalWord H u) (hd : RationalWord H δ)
    (ht : Walk.Timers E 17 (fun i => (B i).packet.pattern)) :
    Walk.Builds E 0 (bodyCost H q b d s R a c (bandsNeeded n m))
      (fun i => (B i).walk h u δ) := by
  let b' := argCost H q b d R a c
  have h₁ := (ha.describe hs hx).mono (show _ ≤ b' by unfold b' argCost; omega)
  have h₂ := ht.mono (show _ ≤ b' by unfold b' argCost; omega)
  have h₃ := (hx.extracted hs).order.mono (show _ ≤ b' by unfold b' argCost; omega)
  have h₄ := (hx.affine hu hd).mono (show _ ≤ b' by unfold b' argCost; omega)
  have h₅ := (idx.divisor hs h E).mono (show _ ≤ b' by unfold b' argCost; omega)
  have hp := (ha.bankSurvey hs idx hx h hr hw).run (B:=fun i => (B i).packet)
    h₁ h₂ h₃ h₄ hs.order h₅ s z
  exact ((ha.encoded hs hx).walk hp).scaled (Scalar.of_word E hd)

variable [Fintype D] [Execution.Address D] [DecidableEq D]

def bankEngine (hm : ∀ i, (B i).Moves h u δ (y i))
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
  have hc := ha.bankScript hs idx (hx q) h hr hw hu hd (Timer.timers x P)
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

end Branch.Access

namespace Direct.RecordCount

variable {H R : ℕ} {u δ : ℝ} {h : 0 < r.beta}
variable (idx : RecordCount r n)

include idx in
def access (hr : r.records n ≤ 2^H) (R : ℕ) :
    Branch.Access H R (H+1) 1 (Branch.storeCost H 1+1)
      (fun x : Instance z h n m g q d s u δ => x.B)
      (fun x => x.start R) (fun x => x.finish R) Instance.y := by
  let a := Instance.access (z:=z) (g:=g) (m:=m) (q:=q) (d:=d) (s:=s) (h:=h)
    (u:=u) (δ:=δ) hr R
  exact { a with count := fun {_ E} _ => idx.field E hr }

include idx in
def engine (z : FinalTime.Stage) (h : 0 < r.beta) (g : ℕ)
    (hs : Branch.Shape r n m q (r.records n) d s H) {t : ℕ}
    (hr : r.records n ≤ 2^t) (hR : b+t+2 ≤ R) (hu : RationalWord H u) (hd : RationalWord H δ) :
    { A : RawScheme (Port z r n m g q d s R) (width H q b d s R (bandsNeeded n m)) //
      (∀ mask, (A.protect.check s mask).budget ≤ cost
        (Fintype.card (Port z r n m g q d s R)) H q b d s R (bandsNeeded n m)) ∧
      Works h u δ A } :=
  (idx.access (z:=z) (g:=g) (h:=h) (u:=u) (δ:=δ) hs.records R).bankEngine hs idx
    (fun v => v.reach) hr hR hu hd

end Direct.RecordCount
end CoulombDynamics.Leaf
