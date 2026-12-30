module

public import CoulombDynamics.Leaf.LocalEvent

/-!
# Execution on a reel of transfer addresses

A walk acts on cached momenta and a reel of transfer slots. The
observation map converts the relevant slots to the alphabet of a
physical path. Output slots outside the stated footprint are unchanged.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


abbrev Reel (m : ℕ) := ℕ → TransferCoins m
abbrev Walk (m : ℕ) (α : Type*) :=
  (α → Lattice) → Reel m → Answer (α → Lattice) (Reel m)

namespace Walk

variable {α σ V β γ : Type*} {n m g s k l : ℕ} {pack : Label n σ → V} {t : Finset V}
  [Fintype β] [Fintype γ] {L : Lookup α pack t} {U W : Walk m α} {a b : ℝ}
  {X Y : Op n m g} {B : Scaled (Config n m g) β a X} {R T : Set ℕ}
  {A : Reel m → β}

def Realizes (L : Lookup α pack t) (W : Walk m α) (B : Scaled (Config n m g) β a X)
    (A : Reel m → β) (R : Set ℕ) (s k : ℕ) : Prop :=
  ∀ (x : Config n m g) (r : Reel m), let z := W (L.velocity x) r
    ∃ y : Config n m g, Respects pack t x y ∧ z.data = L.velocity y ∧
      (∀ i, i ∉ R → z.address i = r i) ∧ B.Trace s k (x,A r) (y,A z.address) z.polar

def stop : Walk m α := fun x r => ⟨x,r,Polar.scalar 0⟩

def adjust (W : Walk m α) (f : (α → Lattice) → (α → Lattice) → Polar → Polar) :
    Walk m α := fun x r =>
  let z := W x r
  { z with polar := f x z.data z.polar }

def times (W : Walk m α) (v : ℝ) := adjust W (fun _ _ p => p.times v)

namespace Realizes

theorem rejected (L : Lookup α pack t) (R : Set ℕ) (s k : ℕ)
    (h : ∀ x r, B.score (x,A r) = 0) : Realizes L stop B A R s k :=
  fun x r => ⟨x,Respects.refl _ _ _,rfl,fun _ _ => rfl,Scaled.Trace.rejected (h x r) _⟩

theorem change (h : Realizes L W B A R s k)
    {C : Scaled (Config n m g) γ b Y} {D : Reel m → γ}
    (tr : ∀ {x y r u p}, B.Trace s k (x,A r) (y,A u) p →
      C.Trace s l (x,D r) (y,D u) p) : Realizes L W C D R s l := by
  intro x r
  obtain ⟨y,hy,hz,ha,hb⟩ := h x r
  exact ⟨y,hy,hz,ha,tr hb⟩

theorem adjust (h : Realizes L W B A R s k)
    (f : (α → Lattice) → (α → Lattice) → Polar → Polar)
    {C : Scaled (Config n m g) γ b Y} {D : Reel m → γ}
    (tr : ∀ {x y r u p}, Respects pack t x y → B.Trace s k (x,A r) (y,A u) p →
      C.Trace s l (x,D r) (y,D u) (f (L.velocity x) (L.velocity y) p)) :
    Realizes L (Walk.adjust W f) C D R s l := by
  intro x r
  obtain ⟨y,hy,hz,ha,hb⟩ := h x r
  refine ⟨y,hy,hz,ha,?_⟩
  dsimp only [Walk.adjust]
  rw [hz]
  exact tr hy hb

theorem mono (h : Realizes L W B A R s k) (hk : k ≤ l) :
    Realizes L W B A R s l := h.change (fun g => g.mono hk)

theorem cast (h : Realizes L W B A R s k) (ha : a = b) (hX : X = Y) :
    Realizes L W (B.cast ha hX) A R s k := h.change (fun g => g.cast ha hX)

theorem mpr (h : Realizes L W B A R s k)
    (he : Scaled (Config n m g) β a Y = Scaled (Config n m g) β a X) (hX : Y = X) :
    Realizes L W (Eq.mpr he B) A R s k := h.change (fun g => g.mpr he hX)

theorem relax (h : Realizes L W B A R s k) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    Realizes L W (B.relax ha hab hb) A R s k := h.change (fun g => g.relax ha hab hb)

theorem factor (h : Realizes L W B A R s k) (v : ℝ) :
    Realizes L (times W v) (B.factor v) A R s k :=
  h.adjust (fun _ _ p => p.times v) (fun _ g => g.factor v)

theorem rename (h : Realizes L W B A R s k) (e : β ≃ γ) :
    Realizes L W (B.rename e) (fun r => e (A r)) R s k := h.change (fun g => g.rename e)

theorem unused [Nonempty γ] (h : Realizes L W B A R s k) (v : γ) :
    Realizes L W (B.unused γ) (fun r => (v,A r)) R s k := h.change (fun g => g.unused v)

theorem observe (h : Realizes L W B A R s k) {D : Reel m → β} (he : ∀ r, A r = D r) :
    Realizes L W B D R s k := funext he ▸ h

theorem footprint (h : Realizes L W B A R s k) (he : R ⊆ T) :
    Realizes L W B A T s k := by
  intro x r
  obtain ⟨y,hy,hz,ha,hb⟩ := h x r
  exact ⟨y,hy,hz,fun i hi => ha i (mt (@he _) hi),hb⟩

end Realizes
end Walk
end CoulombDynamics.Leaf
