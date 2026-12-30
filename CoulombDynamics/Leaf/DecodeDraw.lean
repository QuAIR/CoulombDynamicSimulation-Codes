module

public import CoulombDynamics.Leaf.NatTable

/-!
# Decoding a request with variable window size

Both a direct scan and a populated window use this decoder.
The width of the draw register is supplied as a binary constant.
The address range need not be polynomial in the precision.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr CoulombDynamics.Leaf.Formula
namespace Request
variable {X : Type*} {I : Type} {E : X → I → ℤ} {b d w q : ℕ}
  {r : X → Request w q} {W f : X → ℕ}

structure Encoded (E : X → I → ℤ) (b : ℕ) (r : X → Request w q) (W f : X → ℕ) where
  count : NatField E b (fun x => (r x).count.val)
  draw : NatField E b (fun x => (r x).draw.val)
  span : NatField E b (fun _ => drawSize w q)
  rows : NatField E b W
  factor : NatField E b f

namespace Encoded

def mono (h : Encoded E b r W f) (hb : b ≤ d) : Encoded E d r W f :=
  ⟨h.count.mono hb,h.draw.mono hb,h.span.mono hb,h.rows.mono hb,h.factor.mono hb⟩

def selector (q b : ℕ) := 2*b+2*(q+2)+7
def variablePower (q b : ℕ) := NatField.exponentCost (q+2) (selector q b) b

def degree (h : Encoded E b r W f) :
    NatField E (selector q b) (fun x => (r x).degree) :=
  (h.count.mod (NatField.small E (q+1) le_rfl)).mono
    (show _ ≤ selector q b by unfold selector; omega)

def size (h : Encoded E b r W f) :
    NatField E (selector q b) (fun x => (r x).size) :=
  (h.count.mod (NatField.small E (q+1) le_rfl)).add (NatField.small E 1 le_rfl)

def bound (h : Encoded E b r W f) :
    NatField E (variablePower q b) (fun x => (r x).bound (W x)) :=
  h.rows.exponent h.size (fun x => Nat.lt_succ_of_le (r x).size_le)

def multiple (h : Encoded E b r W f) :
    Scalar E (variablePower q b + 1) (fun x => (f x:ℝ)^(r x).degree) :=
  (h.factor.exponent h.degree
    (fun x => (r x).degree_lt.trans (Nat.lt_succ_self _))).scalar.congr (by intro x; simp)

def indexCost (q b : ℕ) := 2*(b+(1+(q+1)*(b+1))+1)+2*b+4

def index (h : Encoded E b r W f) {i : ℕ} (hi : i < q+1) :
    NatField E (indexCost q b) (fun x => (r x).index (W x) i) := by
  exact ((h.draw.div (h.rows.pow i)).mod h.rows).mono
    (show _ ≤ indexCost q b by unfold indexCost; gcongr)

def under (q b d : ℕ) := 1+(q+1)*(q+1+1+selector q b+3+d+3+3)

def sortedCost (q b : ℕ) :=
  under q b (under q b (1+(indexCost q b + indexCost q b + 3)+3))

def sorted (h : Encoded E b r W f) :
    Flag E (sortedCost q b) (fun x => (r x).sorted (W x)) := by
  let P (i j : ℕ) (x : X) :=
    i < j → (r x).index (W x) i < (r x).index (W x) j
  have hp (i : ℕ) (hi : i < q+1) (j : ℕ) (hj : j < q+1) :
      Flag E (1+(indexCost q b + indexCost q b + 3)+3) (P i j) :=
    (Flag.literal E (i < j)).imp ((h.index hi).lt (h.index hj))
  have hh := Flag.below (fun i x => ∀ j, j < (r x).size → P i j x) h.size
    (fun x => (r x).size_le) (fun i hi => Flag.below (P i) h.size
      (fun x => (r x).size_le) (hp i hi))
  refine hh.congr ?_
  intro x
  exact ⟨fun g i j hij hj => g i (hij.trans hj) j hj hij,
    fun g i _ j hj hij => g i j hij hj⟩

def testCost (q b : ℕ) := sortedCost q b + 4*variablePower q b + 8*b + 8*q + 60

def valid (h : Encoded E b r W f) :
    Flag E (testCost q b) (fun x => (r x).Valid (W x)) := by
  have hc := (NatField.small E _ (Walk.binarySize_bound (q+1))).fresh
    (NatField.small E (q+1) le_rfl) h.count
  have hd := h.span.fresh h.bound h.draw
  refine (((hc.and hd).and h.sorted).mono ?_).congr ?_
  · unfold testCost; omega
  · exact fun _ => ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩,fun g => ⟨⟨g.count,g.draw⟩,g.sorted⟩⟩

def cardCost (q b : ℕ) := testCost q b + selector q b + 1 + 2

def card (h : Encoded E b r W f) :
    NatField E (cardCost q b) (fun x => ((r x).selected (W x)).card) := by
  refine (NatField.choose h.valid h.size (NatField.small E 0 le_rfl)).congr ?_
  intro x
  by_cases he : (r x).Valid (W x)
  · rw [ite_eq_left he,(r x).selected_card he]
  · simp [selected,he]

end Encoded
end Request
end CoulombDynamics.Leaf
