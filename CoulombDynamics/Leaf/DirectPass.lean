module

public import CoulombDynamics.Leaf.DirectClean
public import CoulombDynamics.Leaf.CachePass

/-!
# Streaming the loaded direct query

The only linear scans are the two cache passes and their adjoints.
The arithmetic engine itself appears as a bounded local fragment.
The resulting walk has depth independent of the table size.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame



open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}



namespace Direct

variable {H R : ℕ} {u δ : ℝ} {h : 0 < r.beta}

namespace Guide

attribute [local instance] replicaAddr

variable (c : Guide z r n m q s R) {a Q k : ℕ}

def loadRate (g : ℕ) :=
  c.address.xorOut.length+1 +
    Pass.quantumRate R (Fintype.card (RecordWires m g)) (binarySize (q+1)) + 1 +
     Pass.sourceRate R (Fintype.card (Window.Position R)) (binarySize (q+1)) + 1

def loadPass (g d : ℕ) (hN : 1 ≤ r.records n) :
    Pass (r.records n) (c.loadRate g) 4 (c.load g d) := by
  have hn : Fintype.card (Fin n) ≤ r.records n := by
    rw [Fintype.card_fin,ScalarSample.records,recordCount_eq]
    omega
  let i := Pass.small hN (le_refl c.address.xorOut.length)
  let q' := (Pass.quantum (electrons n r c.fits) (RecordWires m g)
    (binarySize (q+1))).mono hn le_rfl le_rfl
  let s' := Pass.source (labels n r c.fits) (metadata n R r) (binarySize (q+1))
  exact ((i.embed Dock.setup).append (q'.embed Dock.quantum)).append (s'.embed Dock.source)

variable (A : RawScheme (Port z r n m g q d s R) a)

def queryRate := c.loadRate g + ((checked A).circuit.length+1) + 1 + c.loadRate g + 1

def queryPass (hN : 1 ≤ r.records n) :
    Pass (r.records n) (c.queryRate A) 6 (c.query A) := by
  let start := (c.loadPass g d hN).embed
    (Function.Embedding.inl : Base z r n m g q d s ⊕ c.Scratch g ↪
      (Base z r n m g q d s ⊕ c.Scratch g) ⊕ (checked A).Aux)
  let step := (Pass.small hN (le_refl (checked A).circuit.length)).embed
    (Exact.insert (c.tap g d) (checked A).Aux)
  exact ((start.append step).append start.adjoint).embed (Staging.link _ _ _)

def rate (Q : ℕ) :=
  Query.gates (Fintype.card (c.workspace A)) d Q
    (c.queryRate A+2*Fintype.card (Wires z n m q s r)+4+50)+50

def circuitPass (hN : 1 ≤ r.records n)
    (hw : Query.width (Fintype.card (c.workspace A)) d Q ≤ k) :
    Pass (r.records n) (c.rate A Q) (6+2+2*(Q+4)+20) (c.circuit A Q hw) :=
  ((c.queryPass A hN).addressed hN).recovered hN Q hw

end Guide
end Direct
end CoulombDynamics.Leaf
