module

public import CoulombDynamics.Leaf.Constants

/-!
# Clock and address of a query

The time stamp and ticket are read from disjoint portions of
the input. Reading the time uses its exact dyadic value.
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

structure Input (E : X → I → ℤ) (B : X → Branch z r n m g q w d s) (v : X → Bits D) where
  fields : Bus E 1 v
  clock : Bus E 1 (fun x => digits d (B x).clock.val)
  address : Tape.Parsed E 1 z (fun x => (B x).ticket) (fun x => (B x).path)

def Input.of_bus (h : Bus E 1 (fun x => (B x).first (v x))) : Input E B v :=
  ⟨h.wire (fun i => .inl (.inl i)),h.wire (fun i => .inl (.inr i)),h.wire Sum.inr⟩

def clockCost (d H : ℕ) :=
  2*(constantCost H+(constantCost H+((wordCost d 1+1)+constantCost d+2)+2))+4

def Input.affine (hx : Input E B v) (hu : RationalWord H u) (hd : RationalWord H δ) :
    Scalar E (clockCost d H) (fun x => u+δ*(B x).time) := by
  have hc : NatField E (wordCost d 1) (fun x => (B x).clock.val) :=
    hx.clock.word.congr (fun x => (value_digits _ _).trans (Nat.mod_eq_of_lt (B x).clock.isLt))
  let hm : RationalWord d (Grid.mesh 1 d) :=
    (RationalWord.nat (2^d) (a:=d) le_rfl).inv.congr (by simp [Grid.mesh,one_div])
  exact (Scalar.of_word E hu).add
    ((Scalar.of_word E hd).mul (hc.scalar.mul (Scalar.of_word E hm)))

def loadCost (H q a : ℕ) := Tape.Parsed.requestCost (span H) q 1 a

def Input.encoded (hx : Input E B v) (hs : Shape r n m q w d s H)
    (hc : NatField E a (fun x => (B x).count)) (hf : NatField E a (fun x => (B x).den)) :
    Request.Encoded E (loadCost H q a)
      (fun x => (B x).request) (fun x => (B x).count) (fun x => (B x).den) :=
  hx.address.request hs.tape.index hs.address hc hf

def Input.extracted (hx : Input E B v) (hs : Shape r n m q w d s H) :
    Tape.Extracted E (Tape.readCost (span H) 1) (fun x => (B x).packet) :=
  hx.address.packet hs.tape

end Branch
end CoulombDynamics.Leaf
