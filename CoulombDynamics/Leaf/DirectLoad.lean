module

public import CoulombDynamics.Leaf.Load
public import CoulombDynamics.Leaf.DirectPayload
public import CoulombDynamics.Leaf.DirectAccess
public import CoulombDynamics.Leaf.KeyNetwork
public import CoulombDynamics.Leaf.StagedClean

/-!
# Loading every requested physical record

The same address vector controls both table passes. The loader maps all
binary configurations, including those outside the electronic encoding,
so the legality argument can use the entire signal block.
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

abbrev Base (z : FinalTime.Stage) (r : ScalarSample p T b) (n m g q d s : ℕ) :=
  Dock.Front (Data n (RecordWires m g)) (Fin d) (Wires z n m q s r)

structure Guide (z : FinalTime.Stage) (r : ScalarSample p T b) (n m q s R : ℕ) where
  fits : r.records n < 2^R
  address : Network (Wires z n m q s r) (Choice q × Fin R)
  run : ∀ x, address.run x = Function.uncurry (key n r (draw z n m q s r x))

def guide (z : FinalTime.Stage) (hs : Branch.Shape r n m q (r.records n) d s H)
    (hR : r.records n < 2^R) :
    { c : Guide z r n m q s R // c.address.size ≤ addressCost H q R } := by
  obtain ⟨p,hp,he⟩ := address_network z hs R
  exact ⟨⟨hR,p,he⟩,hp⟩

namespace Guide

local instance replicaAddr : Execution.Address r.Replica := ⟨_,CoulombDynamics.Uniform.replicaOrder r⟩

variable (c : Guide z r n m q s R)

abbrev Scratch (g : ℕ) :=
  Dock.Buffer (Choice q × Fin R) (Choice q × RecordWires m g) (Choice q × Window.Position R)
    (Cache.Work R (binarySize (q+1))) ((Choice q × Fin R) ⊕ c.address.Mem)

def bufferDec (J B C X M : Type) [DecidableEq J] [DecidableEq B] [DecidableEq C]
    [DecidableEq X] [DecidableEq M] : DecidableEq (Dock.Buffer J B C X M) :=
  inferInstance

instance scratchDecidable (g : ℕ) : DecidableEq (c.Scratch g) :=
  bufferDec (Choice q × Fin R) (Choice q × RecordWires m g) (Choice q × Window.Position R)
    (Cache.Work R (binarySize (q+1))) ((Choice q × Fin R) ⊕ c.address.Mem)

def load (g d : ℕ) : Code (Base z r n m g q d s ⊕ c.Scratch g) :=
  Dock.prepare c.address.xorOut
    (Cache.gather (electrons n r c.fits) (RecordWires m g) (binarySize (q+1)))
    (Cache.classical (labels n r c.fits) (metadata n R r) (binarySize (q+1))) (Fin d)

def layout (x : Bits (Data n (RecordWires m g))) (i : Bits (Fin d))
    (a : Bits (Wires z n m q s r)) : Bits (Base z r n m g q d s ⊕ c.Scratch g) :=
  let f := draw z n m q s r a
  Dock.state (Cache.clear (electrons n r c.fits) x (key n r f)) i a
    (Function.uncurry (key n r f)) (cache n r x c.fits f)


theorem load_sends (x : Bits (Data n (RecordWires m g))) (i : Bits (Fin d))
    (a : Bits (Wires z n m q s r)) :
    Sends (Code.compile (c.load g d)) (Sum.elim (Sum.elim (Sum.elim x i) a) 0)
      (c.layout x i a) := by
  let f := draw z n m q s r a
  let k : Choice q → Word R := key n r f
  let e := electrons n r c.fits
  let l := labels n r c.fits
  let d' := metadata n R r
  refine Dock.prepare_sends c.address.xorOut
    (Cache.gather e (RecordWires m g) (binarySize (q+1)))
    (Cache.classical l d' (binarySize (q+1))) x (Cache.clear e x k) i a
    (Function.uncurry k) (Cache.answer e (Scan.row x) k) (Cache.answer l d' k)
    ?_ (Cache.gather_sends e x k (no_conflict n r c.fits f))
    (Cache.classical_sends l d' k)
  have hp := c.address.cleanOut_moves a
  rw [c.run] at hp
  exact hp

def stage (g d : ℕ) : Staging (Base z r n m g q d s) (c.Scratch g) where
  code := c.load g d
  output x :=
    c.layout (fun i => x (.inl (.inl i))) (fun i => x (.inl (.inr i))) (fun i => x (.inr i))
  sends x := by
    have hx : x = Sum.elim (Sum.elim (fun i => x (.inl (.inl i))) (fun i => x (.inl (.inr i))))
        (fun i => x (.inr i)) := by
      funext j
      rcases j with (_|_)|_ <;> rfl
    rw [hx]
    exact c.load_sends _ _ _

abbrev tap (g d : ℕ) :
    Port z r n m g q d s R ↪ Base z r n m g q d s ⊕ c.Scratch g :=
  Dock.use

theorem stage_eq (x : Bits (Data n (RecordWires m g))) (i : Bits (Fin d))
    (a : Bits (Wires z n m q s r)) :
    (c.stage g d).inject (Sum.elim (Sum.elim x i) a) = c.layout x i a := rfl

end Guide
end Direct
end CoulombDynamics.Leaf
