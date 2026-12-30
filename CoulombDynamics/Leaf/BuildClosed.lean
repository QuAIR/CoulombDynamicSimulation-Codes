module

public import CoulombDynamics.Leaf.BuildOpen
public import CoulombDynamics.Leaf.Dress

/-!
# Closed chains and variable split points

One additional energy test closes the open chain. A binary
split register chooses one of at most q possible suffixes of
this chain.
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
namespace Walk

variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d j m q : ℕ}
  {U W : X → Walk m (Position q)} {A : X → Prop} {p : X → Polar} {v : X → ℝ}

variable {H s : ℕ} {M : X → Position q → Marker} {p₀ : Parameters} {κ w : X → ℝ}

variable {J : ℕ} {P : X → Pattern (Position q) J q} {D : X → ℝ} {u : X → ℕ}

namespace Survey
variable {k i l : ℕ} {v : X → ℕ}

def closed (q J H s b : ℕ) :=
  q*step q J H s b + gapCost q b (windowCost J b) 0 + 2*payCost J b + 9

def inverse (h : Survey E m H b P p₀ M κ D) (hi : i+k < q) (ha : a ≤ 2) (s : ℕ) :
    Builds E a (closed q J H s b)
      (fun x => (P x).inverse (m:=m) s p₀ (M x) (κ x) (D x) i k) := by
  have hv := Dyad.mod (h.read.band i (by omega)) h.bands
  have hr := h.raw (a:=a+1) (l:=i+1) hi (by omega) hv (by omega) s
  have hc := (hr.band (by omega) h.prefactor (hv.power h.scale)).times
    (h.read.payment (i:=i) (by omega))
  exact hc.mono (show _ ≤ closed q J H s b by unfold closed; gcongr; omega)

def retained (h : Survey E m H b P p₀ M κ D) (hi : i+k < q) (ha : a ≤ 2) (s : ℕ) :
    Builds E a (closed q J H s b)
      (fun x => (P x).retained (m:=m) s p₀ (M x) (κ x) (D x) i k) := by
  have hr := h.raw (a:=a+1) (l:=i+1) hi (by omega) (Dyad.zero E b h.bands) (by omega) s
  have hd := (h.scale.pow 2).mono (show _ ≤ windowCost J b by unfold windowCost; omega)
  refine (hr.pass (by omega) h.prefactor hd).mono ?_
  have := Nat.mul_le_mul_right (step q J H s b) (show k+1 ≤ q by omega)
  unfold closed
  omega

def choiceCost (q b : ℕ) := 2*b+2*(q+1)+4

def choice (h : Readable E b P) (hl : l < q) (hd : d < q) :
    NatField E (choiceCost q b) (fun x => (P x).choice d l) :=
  (h.ctrl l hl).mod (NatField.small E (d+1) (show d+1 ≤ q from hd))

def suffixCost (q J H s b : ℕ) :=
  selectCost q (closed q J H s b) (choiceCost q b)

def suffix (h : Survey E m H b P p₀ M κ D) (hl : l < q) (hd : d < q)
    (F : ℕ → X → Walk m (Position q))
    (hf : ∀ j, j ≤ d → Builds E a (closed q J H s b) (F j)) :
    Builds E a (suffixCost q J H s b) (fun x => F ((P x).choice d l) x) := by
  have h' := Builds.choose (l:=d+1) F (choice h.read hl hd)
    (fun j hj => hf j (Nat.le_of_lt_succ hj)) (fun x => Nat.lt_succ_of_le ((P x).choice_le _ _))
  exact h'.mono (show _ ≤ suffixCost q J H s b by unfold suffixCost selectCost; gcongr <;> omega)

def outer (h : Survey E m H b P p₀ M κ D)
    (hi : i+d < q) (hl : l < q) (ha : a ≤ 2) (s : ℕ) :
    Builds E a (suffixCost q J H s b)
      (fun x => let j := (P x).choice d l
                (P x).inverse (m:=m) s p₀ (M x) (κ x) (D x) (i+(d-j)) j) :=
  h.suffix hl (d:=d) (by omega)
    (fun j x => (P x).inverse s p₀ (M x) (κ x) (D x) (i+(d-j)) j)
    (fun j hj => h.inverse (by omega) ha s)

def inner (h : Survey E m H b P p₀ M κ D)
    (hi : i+d < q) (hl : l < q) (ha : a ≤ 2) (s : ℕ) :
    Builds E a (suffixCost q J H s b)
      (fun x => let j := (P x).choice d l
                (P x).retained (m:=m) s p₀ (M x) (κ x) (D x) (i+(d-j)) j) :=
  h.suffix hl (d:=d) (by omega)
    (fun j x => (P x).retained s p₀ (M x) (κ x) (D x) (i+(d-j)) j)
    (fun j hj => h.retained (by omega) ha s)

end Survey

end Walk
end CoulombDynamics.Leaf
