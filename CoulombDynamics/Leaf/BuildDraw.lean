module

public import CoulombDynamics.Leaf.DecodeDraw
public import CoulombDynamics.Leaf.Delivery

/-!
# Completing a request and retiming a walk

The valid bit controls the entire weighted script. The output
uses the three repetition factors, physical subinterval length
and normalization by one half.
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

namespace Encoded
open Walk
variable {a m : ℕ} {U : X → Walk m (Position q)}

def walkCost (q b : ℕ) :=
  2*(variablePower q b + 1)+9 +
  (2*(b+1+4*(b+variablePower q b+1+1)+18)+9) +
  (2*(2*(q+1+1)+1+1+4*(2*(q+1+1)+1+(q+1+1)+1+1)+18)+9) +
  13 + 24*testCost q b + 84

def walk (h : Encoded E b r W f) (hu : Builds E a d U) :
    Builds E a (d+walkCost q b) (fun x => (r x).walk (W x) (f x) (U x)) := by
  have hg := h.span.gain h.bound
  have hc := (NatField.small E _ (binarySize_bound (q+1))).gain
    (NatField.small E (q+1) le_rfl)
  have hp := (((hu.times h.multiple).times hg).times hc).branch (Builds.stop _ _) h.valid
  refine (hp.mono ?_).congr ?_
  · unfold walkCost; omega
  · intro x
    by_cases he : (r x).Valid (W x) <;> simp [Request.walk,he]
    rfl

def located {β : Type} {V : X → Type} {C : ∀ x, Catalog β (V x)}
    {e : ∀ x, Fin (W x) ↪ V x} (h : Encoded E b r W f)
    (hv : ∀ i, Flag E d (fun x => ((r x).focus (C x) (e x)).valid (i : Position q))) :
    Located E (cardCost q b + d) (fun x => (r x).focus (C x) (e x)) := by
  refine ⟨fun x => Lookup.serial _ _ _ _,fun i => (hv i).mono (by omega),?_,?_⟩
  · refine (h.card.mono (Nat.le_add_right _ d)).congr ?_
    intro x
    rw [Finset.card_map]
  · intro x
    rw [Finset.card_map]
    exact (r x).selected_le _

end Encoded
end Request

namespace Walk

variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d m q : ℕ}
  {U : X → Walk m (Position q)} {δ : X → ℝ}

def scaled (U : Walk m (Position q)) (δ : ℝ) := (U.times δ).times 2

def Builds.scaled (h : Builds E a b U) (hd : Scalar E d δ) :
    Builds E a (b+2*d+24) (fun x => Walk.scaled (U x) (δ x)) :=
  (h.times hd).times (Scalar.two E)

end Walk
end CoulombDynamics.Leaf
