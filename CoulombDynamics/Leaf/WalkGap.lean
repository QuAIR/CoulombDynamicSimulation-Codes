module

public import CoulombDynamics.Leaf.Walk
public import CoulombDynamics.Leaf.TraceBand

/-!
# Kinetic tests on cached records

All tests use the local gap. Their effects multiply the running
score, including on rejected branches with arbitrary stored phases.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


theorem Scaled.Trace.congr {ι β : Type*} [DecidableEq ι] [Fintype β]
    {s k : ℕ} {a : ℝ} {X : Matrix ι ι ℂ} {B : Scaled ι β a X}
    {x y : ι × β} {p u : Polar}
    (h : B.Trace s k x y p) (he : u.value = p.value) : B.Trace s k x y u := by
  obtain ⟨j,hj,hd⟩ := h.models
  exact ⟨⟨j,hj,he.trans hd⟩,h.forward⟩

namespace Walk

variable {α σ V β γ : Type*} {n m g s k l : ℕ} {pack : Label n σ → V} {t : Finset V}
  [Fintype β] [Fintype γ] {L : Lookup α pack t} {U W : Walk m α} {a b : ℝ}
  {X Y : Op n m g} {B : Scaled (Config n m g) β a X} {R T : Set ℕ}
  {A : Reel m → β}

variable [Fintype α] {κ w r : ℝ}

def gap (κ : ℝ) (x y : α → Lattice) :=
  κ * (∑ i, Model.sq (y i)) - κ * (∑ i, Model.sq (x i))

def clip (r d : ℝ) : ℝ := if |d| ≤ r then 1 else 0
def cut (r d : ℝ) : ℝ := if r < |d| ∧ |d| ≤ 2*r then d⁻¹ else 0

def pass (W : Walk m α) (κ r : ℝ) :=
  adjust W (fun x y p => p.times (clip r (gap κ x y)))

def band (W : Walk m α) (κ r : ℝ) :=
  adjust W (fun x y p => p.times (cut r (gap κ x y)))

def picture (W : Walk m α) (κ d u : ℝ) :=
  adjust W (fun x y p => p.picture (gap κ x y) d u)

theorem gap_eq (κ : ℝ) {x y : Config n m g} (h : Respects pack t x y) :
    gap κ (L.velocity x) (L.velocity y) = energy κ y - energy κ x := L.kinetic_gap κ h

namespace Realizes

theorem pass (h : Realizes L W B A R s k) (κ r : ℝ) :
    Realizes L (W.pass κ r) (B.pass (energy κ) r) A R s k := by
  apply h.adjust
  intro x y v u p hy ht
  apply (ht.pass _ _).congr
  rw [gap_eq κ hy]
  simp only [clip,Polar.passing]
  split <;> simp

theorem shrink {B : Scaled (Config n m g) β a (Frame.pass (energy κ) w X)}
    (h : Realizes L W B A R s k) (hr : r ≤ w) :
    Realizes L (W.pass κ r) (B.shrink hr) A R s k := (h.pass _ _).cast _ _

theorem lowShrink {B : Scaled (Config n m g) β a (Frame.low (energy κ) w X)}
    (h : Realizes L W B A R s k) (hr : r ≤ w^2) :
    Realizes L (W.pass κ r) (B.lowShrink hr) A R s k := h.shrink hr

theorem band {B : Scaled (Config n m g) β a (Frame.pass (energy κ) (2*r) X)}
    (h : Realizes L W B A R s k) (hr : 0 < r) :
    Realizes L (W.band κ r) (B.band hr) A R s k := by
  apply h.adjust
  intro x y v u p hy ht
  apply (ht.band _).congr
  rw [gap_eq κ hy]
  simp only [cut,Polar.divideBand]
  split <;> simp

theorem picture (h : Realizes L W B A R s k) (κ d u : ℝ) :
    Realizes L (W.picture κ d u) (B.inPicture (energy κ) d u) A R s k := by
  apply h.adjust
  intro x y v u p hy ht
  rw [gap_eq κ hy]
  exact ht.inPicture _ _ _

end Realizes
end Walk
end CoulombDynamics.Leaf
