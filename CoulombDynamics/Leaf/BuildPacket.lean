module

public import CoulombDynamics.Leaf.BuildHigh
public import CoulombDynamics.Leaf.Packet

/-!
# Compiling the inner path packet

The same driver handles a bare collision, an inverse rotation,
and a retained trajectory. Each packet describes a bounded
walk in the cache independent of the total particle count.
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

namespace Survey

def bareCost (q H s b : ℕ) :=
  pairCost q H s (b+2) + wordCost q b + gapCost q b b b + 13 + 24*(b+3+3) + 84

def bare (h : Survey E m H b P p₀ (fun x => (L x).marker S) κ D)
    (hl : Located E b L) (hu : Scalar E b u) (hq : 1 ≤ q)
    (hr : Scalar E b (fun _ => bareDivisor (recordCount n σ) (p₀.cutoff m))) (s : ℕ) :
    Builds E 0 (bareCost q H s b)
      (fun x => direct (m:=m) (L x) s p₀ S (κ x) (u x) (fetch (P x).pair 0 1)) := by
  have hh := h.read.fetch (k:=1) (l:=0) hq
  have h' := h.mono (Nat.le_add_right b 2)
  have hh' := hh.mono (Nat.le_add_right b 2)
  have hz := (Scalar.zero E).mono (Nat.le_add_left 2 b)
  have hp := Builds.hit (a:=1) h'.grid h'.marked h'.box hz hz
    (fun x => fetch (P x).pair 0 1 0) (hh'.left 0) (hh'.right 0) ⟨0,hq⟩ s false
  have hg := (hp.word hl hh hq).picture (by omega) h.prefactor hr hu
  have ht := hl.count.le (NatField.small E 2 le_rfl)
  refine (hg.branch (Builds.stop _ _) ht).congr ?_
  intro x
  by_cases he : (t x).card ≤ 2 <;> simp [direct,he]

def packetCost (q J H s b : ℕ) :=
  bareCost q H s b + rotationCost q J H s b + centralCost q J H s b

def run {B : X → Packet m J q}
    (h : Survey E m H b (fun x => (B x).pattern) p₀ (fun x => (L x).marker S) κ
      (fun _ => chosenScale (recordCount n σ) m J q))
    (hl : Located E b L) (ht : Timers E b (fun x => (B x).pattern))
    (ho : NatField E b (fun x => (B x).order.val)) (hu : Scalar E b u) (hq : 1 ≤ q)
    (hr : Scalar E b (fun _ => bareDivisor (recordCount n σ) (p₀.cutoff m)))
    (s : ℕ) (z : FinalTime.Stage) :
    Builds E 0 (packetCost q J H s b)
      (fun x => (B x).run z (L x) s p₀ S (κ x) (u x)) := by
  cases z with
  | bare => exact (h.bare hl hu hq hr s).mono (by unfold packetCost; omega)
  | rotation => exact (h.rotation hl ho hu hq s).mono (by unfold packetCost; omega)
  | central => exact (h.central hl ht ho hu hq s).mono (by unfold packetCost; omega)

end Survey

end Walk
end CoulombDynamics.Leaf
