module

public import CoulombDynamics.Leaf.BuildClosed

/-!
# Control fields of the decorated chain

The split count, direction and averaging factors depend only
on immutable fields. Averaging an inactive branch uses unit
factors and never duplicates the preceding computation.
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

namespace Formula.Flag
variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b n : ℕ} {f : X → ℕ}

def lookupCost (n a b : ℕ) := 1+n*(2*a+2*(n+1)+5+b+3+4+3)+4

def select (P : ℕ → X → Prop) (hf : NatField E a f)
    (h : ∀ j, j < n → Flag E b (P j)) (hj : ∀ x, f x < n) :
    Flag E (lookupCost n a b) (fun x => P (f x) x) := by
  have hc := Flag.any (n:=n) (fun j x => f x = j ∧ P j x) fun j hj =>
    (hf.eq (NatField.small E j hj.le)).and (h j hj)
  refine hc.congr ?_
  intro x
  constructor
  · rintro ⟨j,_,rfl,h⟩
    exact h
  · exact fun h => ⟨_,hj x,rfl,h⟩

end Formula.Flag

namespace Walk

variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d j m q : ℕ}
  {U W : X → Walk m (Position q)} {A : X → Prop} {p : X → Polar} {v : X → ℝ}

variable {H s : ℕ} {M : X → Position q → Marker} {p₀ : Parameters} {κ w : X → ℝ}

variable {J : ℕ} {P : X → Pattern (Position q) J q} {D : X → ℝ} {u : X → ℕ}

namespace Survey
variable {k i l : ℕ} {v : X → ℕ}

def directionCost (q b : ℕ) :=
  Flag.lookupCost q (q+1+(2*(q+1)+2*choiceCost q b+7)+1) b

def direction (h : Readable E b P) (hi : i+d < q) (hl : l < q) :
    Flag E (directionCost q b)
      (fun x => (P x).tag (i+(d-(P x).choice d l)) = 0) := by
  have j := choice h hl (show d < q by omega)
  have v := (NatField.small E i (show i ≤ q by omega)).add
    ((NatField.small E d (show d ≤ q by omega)).sub j)
  exact Flag.select (fun i x => (P x).tag i = 0) v h.tag (by intro x; omega)

def averageCost (q b : ℕ) := 8*b + 2*payCost (q+1) b + 8*(q+3) + 80

def ctrl_payment (h : Readable E b P) (hl : l < q) (hd : d < q) :
    Scalar E (payCost (q+1) b)
      (fun x => pay (binarySize (q+1)) (d+1) ((P x).ctrl l).val) :=
  (NatField.small E _ (binarySize_bound (q+1))).pay
    (NatField.small E (d+1) (show d+1 ≤ q+1 by omega)) (h.ctrl l hl)

def recip (E : X → I → ℤ) (hd : d < q) :
    Scalar E (4*(q+3)+16) (fun _ => ((d:ℝ)+1)⁻¹) := by
  refine (NatField.small E (d+1) (show d+1 ≤ q+1 by omega)).scalar.inv.congr ?_
  intro x
  simp

def average (h : Readable E b P) (hl : l < q) (hd : d < q) (hw : Builds E a j W) :
    Builds E a (j+averageCost q b) (fun x => (P x).average d l (W x)) := by
  exact ((hw.times (ctrl_payment h hl hd)).times (recip E hd)).mono
    (show _ ≤ j+averageCost q b by unfold averageCost; omega)

def if_average (h : Readable E b P) (hl : l < q) (hd : d < q)
    (hc : Flag E b A) (hw : Builds E a j W) :
    Builds E a (j+averageCost q b)
      (fun x => if A x then (P x).average d l (W x) else W x) := by
  have h₁ := Scalar.choose hc (ctrl_payment h hl hd) (Scalar.one E)
  have h₂ := Scalar.choose hc (recip E hd) (Scalar.one E)
  refine (((hw.times h₁).times h₂).mono ?_).congr ?_
  · unfold averageCost; omega
  · intro x
    by_cases hx : A x <;> simp [hx,Pattern.average]

end Survey

end Walk
end CoulombDynamics.Leaf
