module

public import CoulombDynamics.Leaf.Survey

/-!
# Open chains with one recursive fragment

A new commutator may place a collision on either side of the
existing subwalk. The existing fragment is used once. Formula
width and script length grow at most linearly in the chain order.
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

def step (q J H s b : ℕ) :=
  2*pairCost q H s (windowCost J b) + 4*gapCost q b (windowCost J b) 0 +
    32*b + 2*payCost J b + 160

def start (h : Survey E m H b P p₀ M κ D)
    (hi : i < q) (hv : Dyad E J b v) (ha : a < 2*q+4) (s : ℕ) :
    Builds E a (step q J H s b)
      (fun x => (P x).first (m:=m) s p₀ (M x) (κ x) (D x) i (v x)) := by
  have hh := h.hits (a:=a+1) hi hi (hv.first h.scale) s
  exact (hh.pass ha h.prefactor (hv.upper h.scale)).mono
    (show _ ≤ step q J H s b by unfold step; omega)

def advance (h : Survey E m H b P p₀ M κ D)
    (hi : i < q) (hl : l < q) (hu : Dyad E J b u) (hv : Dyad E J b v)
    (ha : a+1 < 2*q+4) (s : ℕ) (hw : Builds E (a+2) d W) :
    Builds E a (d+step q J H s b)
      (fun x => ((P x).nextBand (m:=m) s p₀ (M x) (κ x) (D x) i l (u x) (v x) (W x)).times
         (pay (binarySize J) J ((P x).band l).val)) := by
  have hh := h.hits (a:=a+2) hi hl (hu.width hv h.scale) s
  have hh' := hh.pass ha h.prefactor (hu.square hv h.scale)
  have hw' := hw.band ha h.prefactor (hu.power h.scale)
  have hk := (hw'.bracket hh' (i:=fun x => (P x).dir l) (h.read.dir l hl)).pass
    (show a < _ by omega) h.prefactor (hv.upper h.scale)
  exact (hk.times (h.read.payment hl)).mono (show _ ≤ d+step q J H s b by unfold step; omega)

def raw (h : Survey E m H b P p₀ M κ D)
    (hi : i+k < q) (hl : l+k ≤ q) (hv : Dyad E J b v)
    (ha : a+2*k < 2*q+4) (s : ℕ) :
    Builds E a ((k+1)*step q J H s b)
      (fun x => (P x).raw (m:=m) s p₀ (M x) (κ x) (D x) i k l (v x)) := by
  induction k generalizing l a v with
  | zero =>
    simp only [zero_add,one_mul,Pattern.raw]
    exact h.start hi hv ha s
  | succ k ih =>
    have hu := Dyad.mod (h.read.band l (by omega)) h.bands
    rw [Nat.succ_mul (k+1)]
    exact h.advance hi (by omega) hu hv (by omega) s (ih (by omega) (by omega) hu (by omega))

end Survey

end Walk
end CoulombDynamics.Leaf
