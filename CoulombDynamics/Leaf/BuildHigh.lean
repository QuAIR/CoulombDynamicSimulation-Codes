module

public import CoulombDynamics.Leaf.BuildWord

/-!
# Variable degree and physical stage selection

The order register activates exactly one prefix of the script.
The final phase uses the difference of the kinetic energies in
the cache, regardless of how the roster was encoded.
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
  {U W : X → Walk m (Position q)} {A : X → Prop} {p : X → Polar}

variable {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {V : X → Type} [∀ x, DecidableEq (V x)]
  {pack : ∀ x, Label n σ → V x} {t : ∀ x, Finset (V x)}
  {L : ∀ x, Lookup (Position q) (pack x) (t x)} {k : ℕ}
  {v : X → Assignment (Position q) k}

variable {J : ℕ} {P : X → Pattern (Position q) J q}

variable {H s : ℕ} {p₀ : Parameters} {S : Charges σ} {κ D u : X → ℝ}
  {o : X → Fin (binarySize q)}

def degreeCost (q d b : ℕ) := selectCost q d (2*b+2*(q+1)+4) + 2*payCost q b + 9

def degree (F : ℕ → X → Walk m (Position q))
    (hf : ∀ k, k < q → Builds E a d (F k))
    (ho : NatField E b (fun x => (o x).val)) (hq : 1 ≤ q) :
    Builds E a (degreeCost q d b) (fun x => Pattern.order (o x) (F ((o x).val % q) x)) := by
  have h₁ := ho.mod (NatField.small E q le_rfl)
  have h₂ := (NatField.small E _ (binarySize_bound q)).pay (NatField.small E q le_rfl) ho
  exact (Builds.choose F h₁ hf (fun x => Nat.mod_lt _ hq)).times h₂

namespace Survey

def rotationCost (q J H s b : ℕ) :=
  degreeCost q (closed q J H s b + fixedCost q b + 2*(2+q*(b+2)+1)+9) b

def centralCost (q J H s b : ℕ) :=
  degreeCost q (coreCost q J H s b + fixedCost q b) b + gapCost q b (2+2*(b+2)) b

def rotation (h : Survey E m H b P p₀ (fun x => (L x).marker S) κ D)
    (hl : Located E b L) (ho : NatField E b (fun x => (o x).val))
    (hu : Scalar E b u) (hq : 1 ≤ q) (s : ℕ) :
    Builds E 0 (rotationCost q J H s b)
      (fun x => (P x).rotation (m:=m) (L x) s p₀ S (κ x) (D x) (u x) (o x)) := by
  refine degree (fun k x => ((P x).fixed (L x) (k+1)
    ((P x).inverse s p₀ ((L x).marker S) (κ x) (D x) (q-(k+1)) k)).times (-(u x ^ k)))
    ?_ ho hq
  intro k hk
  have hi := h.inverse (i:=q-(k+1)) (k:=k) (by omega) (a:=0) (by decide) s
  exact ((hi.fixed hl h.read (show k+1 ≤ q from hk)).times (hu.pow k).neg).mono
    (by gcongr)

def central (h : Survey E m H b P p₀ (fun x => (L x).marker S) κ D)
    (hl : Located E b L) (ht : Timers E b P) (ho : NatField E b (fun x => (o x).val))
    (hu : Scalar E b u) (hq : 1 ≤ q) (s : ℕ) :
    Builds E 0 (centralCost q J H s b)
      (fun x => (P x).central (m:=m) (L x) s p₀ S (κ x) (D x) (u x) (o x)) := by
  have hp := degree (a:=1) (d:=coreCost q J H s b + fixedCost q b)
    (fun k x => (P x).fixed (L x) (k+1)
      ((P x).core s p₀ ((L x).marker S) (κ x) (D x) (q-(k+1)) (q-(k+1)) k))
    (fun k hk => (h.core ht hk (by decide) s).fixed hl h.read hk) ho hq
  exact hp.picture (by omega) h.prefactor (h.scale.pow 2) hu

end Survey

end Walk
end CoulombDynamics.Leaf
