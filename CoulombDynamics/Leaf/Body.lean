module

public import CoulombDynamics.Leaf.Access

/-!
# Assembling a full physical packet script

All three stages use the same digital interface. The scale
and the time mesh are constructed from rational constants and
the encoded request.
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

def argCost (H q b d R a c : ℕ) :=
  17 + Tape.readCost (span H) 1 + physicalCost H + Payload.metadataCost b R c +
    Request.Encoded.cardCost q (loadCost H q a) + c + clockCost d H

def bodyCost (H q b d s R a c J : ℕ) :=
  Walk.Survey.packetCost q J (span H) s (argCost H q b d R a c) +
    Request.Encoded.walkCost q (loadCost H q a) + 2*constantCost H + 24

def initCost (H c : ℕ) := Payload.Loaded.readCost (span H) c + Tape.readCost (span H) 1 + 1

namespace Access
variable (ha : Access H R a c l B v v' y) (hs : Shape r n m q w d s H)
include ha hs

def init (hx : Input E B v) :
    ∀ j, Integer E (initCost H c) (fun i =>
      Walk.store (B i).velocity (B i).packet.reel 0 j) :=
  Timer.init ((ha.loaded hs hx).vectors hs.grid.cutoff hs.field) (hx.extracted hs).reel

def survey (hx : Input E B v) (h : 0 < r.beta)
    (hr : r.records n ≤ 2^t) (hw : b+t+2 ≤ R) :
    Walk.Survey E m (span H) (argCost H q b d R a c)
      (fun i => (B i).packet.pattern) (r.box h) (fun i => (B i).focus.marker r.table)
      (fun _ => r.kappa)
      (fun _ => chosenScale (recordCount n r.Replica) m (bandsNeeded n m) q) := by
  have hm := Payload.marked (ha.loaded hs hx).header hr hw
  exact ⟨hs.grid,hm.mono (by unfold argCost; omega),
    (hs.box h E).mono (by unfold argCost; omega),(hs.kappa E).mono (by unfold argCost; omega),
    (hs.scale E).mono (by unfold argCost; omega),
    (hx.extracted hs).path.mono (by unfold argCost; omega),bandsNeeded_pos _ _⟩

def script (hx : Input E B v) (h : 0 < r.beta)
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
  have h₅ := (hs.divisor h E).mono (show _ ≤ b' by unfold b' argCost; omega)
  have hp := (ha.survey hs hx h hr hw).run (B:=fun i => (B i).packet)
    h₁ h₂ h₃ h₄ hs.order h₅ s z
  exact ((ha.encoded hs hx).walk hp).scaled (Scalar.of_word E hd)

end Access

end Branch
end CoulombDynamics.Leaf
