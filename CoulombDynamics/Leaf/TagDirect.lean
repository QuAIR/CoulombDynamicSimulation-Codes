module

public import CoulombDynamics.Leaf.DirectPass
public import CoulombDynamics.Leaf.TagCircuit
public import CoulombDynamics.Leaf.TagSource

/-!
# Ordered sources for the direct scan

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

open CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor.Overlay

attribute [local instance] sourceAddress

variable (c : Guide z r n m q s R) {a Q k : ℕ}

variable {L : ℕ}

def loadTag (g d : ℕ) (y : Bank p.sources) (hy : y = slots r L) (hL : 2*r.records n ≤ 2^L) :
    TagWalk (r.records n) (c.loadRate g) 4 2 (c.load g d) := by
  have hn : Fintype.card (Fin n) ≤ r.records n := by
    rw [Fintype.card_fin,ScalarSample.records,recordCount_eq]
    omega
  let i := TagWalk.leaf (r.records n) (le_refl c.address.xorOut.length)
    (c.address.xorOut_labelled.mono (by decide : 1 ≤ 2))
  let q' := (TagWalk.quantum (electrons n r c.fits) (RecordWires m g)
    (binarySize (q+1)) (Fintype.card_fin n).symm
    (quantumLine n r c.fits (RecordWires m g))).mono hn le_rfl le_rfl
  let s' := TagWalk.source (labels n r c.fits) (metadata n R r) (binarySize (q+1))
    (rowCount_eq hy hL) (sourceLine c.fits y hy hL)
  exact ((i.embed Dock.setup).append (q'.embed Dock.quantum)).append (s'.embed Dock.source)

variable (A : RawScheme (Port z r n m g q d s R) a)

/-- This code path needs only the two physical scans and the local query.
The description of output basis states belongs to the semantic proof. -/
def emittedQuery : Code (Base z r n m g q d s ⊕ c.Scratch g ⊕ (checked A).Aux) :=
  let first := Code.onWires
    (Function.Embedding.inl : Base z r n m g q d s ⊕ c.Scratch g ↪
      (Base z r n m g q d s ⊕ c.Scratch g) ⊕ (checked A).Aux) (c.load g d)
  Code.onWires (Staging.link _ _ _) (first ++
    Code.onWires (Exact.insert (c.tap g d) (checked A).Aux) (checked A).circuit ++
    Code.inverse first)

theorem emittedQuery_eq : c.emittedQuery A = c.query A := rfl

def emittedCircuit (Q : ℕ) (hw : Query.width (Fintype.card (c.workspace A)) d Q ≤ k) :=
  Query.circuit (Query.addressed (c.emittedQuery A)) Q hw

theorem emittedCircuit_eq (Q : ℕ)
    (hw : Query.width (Fintype.card (c.workspace A)) d Q ≤ k) :
    c.emittedCircuit A Q hw = c.circuit A Q hw := rfl

def queryTag (y : Bank p.sources) (hy : y = slots r L) (hL : 2*r.records n ≤ 2^L) :
    TagWalk (r.records n) (c.queryRate A) 6 (s+a+2) (c.emittedQuery A) := by
  let start := ((c.loadTag g d y hy hL).widen (by omega : 2 ≤ s+a+2)).embed
    (Function.Embedding.inl : Base z r n m g q d s ⊕ c.Scratch g ↪
      (Base z r n m g q d s ⊕ c.Scratch g) ⊕ (checked A).Aux)
  let small := (A.protect.labelled s (direction z r n m g q d s R)).mono (Nat.le_succ _)
  let step := (TagWalk.leaf (r.records n) (le_refl (checked A).circuit.length) small).embed
    (Exact.insert (c.tap g d) (checked A).Aux)
  exact ((start.append step).append start.adjoint).embed (Staging.link _ _ _)

def circuitTag (y : Bank p.sources) (hy : y = slots r L) (hL : 2*r.records n ≤ 2^L)
    (hw : Query.width (Fintype.card (c.workspace A)) d Q ≤ k) :
    TagWalk (r.records n) (c.rate A Q) (6+2+2*(Q+4)+20) (s+a+2+1) (c.emittedCircuit A Q hw) :=
  Query.circuitTag (Query.addressedTag (c.queryTag A y hy hL) (by omega)) (by omega) Q hw

end Guide
end Direct
end CoulombDynamics.Leaf
