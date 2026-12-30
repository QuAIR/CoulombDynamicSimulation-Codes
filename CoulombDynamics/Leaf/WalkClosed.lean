module

public import CoulombDynamics.Leaf.WalkOpen

/-!
# Closing an addressed cache walk

The terminal band of an inverse consumes the head label.
The corresponding wires of the low-pass walk are idle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace Pattern
open Walk Slots

variable {α σ V : Type*} {n m g s J q k j : ℕ} {pack : Label n σ → V} {t : Finset V}
  (P : Pattern α J q) (L : Lookup α pack t)

section
variable [Fintype α] (s : ℕ) (p : Parameters) (z : α → Marker) (κ D : ℝ)

def inverse (a k : ℕ) : Walk m α :=
  let u := (P.band a).val % J
  ((P.raw s p z κ D a k (a+1) u).band κ (radius D (bandScale u))).times
    (pay (binarySize J) J (P.band a).val)

def retained (a k : ℕ) : Walk m α :=
  (P.raw s p z κ D a k (a+1) 0).pass κ (D^2)

end

theorem exposed_sub (a k : ℕ) : exposed a (a+1) k ⊆ Set.Ico a (a+(k+1)) := by
  intro i hi
  simp only [exposed,Set.mem_union,Set.mem_singleton_iff,Set.mem_Ico] at hi ⊢
  omega

variable [Fintype α] (p : Parameters) (S : Charges σ) {κ D : ℝ}
  (hm : 1 ≤ m) (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D) (hJ : 1 ≤ J)
  (hc : Covers (energy κ : Config n m g → ℝ) D J) (hs : 8 ≤ s)

include hs

theorem inverse_realizes (a k : ℕ) (he : P.Ready L a (k+1)) :
    Realizes L (P.inverse s p (L.marker S) κ D a k)
      (inversePath p S hm hκ hD hJ hc k (P.edges L a (k+1)))
      (P.chain a (k+1)) (Set.Ico a (a+(k+1))) s (k+1) := by
  let : NeZero J := ⟨by omega⟩
  unfold inversePath closeInverse inverse
  apply Realizes.cast
  apply Realizes.relax
  refine Realizes.observe ?_ (P.close a k)
  apply Realizes.rename
  apply Realizes.unused
  apply Realizes.binary
  apply Realizes.relax
  apply Realizes.band
  exact (P.raw_realizes L p S hm hκ hD hJ hc hs a k (a+1) _ (by omega) he).footprint
    (exposed_sub a k)

theorem retained_realizes (a k : ℕ) (he : P.Ready L a (k+1)) :
    Realizes L (P.retained s p (L.marker S) κ D a k)
      (lowPath p S hm hκ hD hJ hc k (P.edges L a (k+1)))
      (P.chain a (k+1)) (Set.Ico a (a+(k+1))) s (k+1) := by
  unfold lowPath closeLow retained
  apply Realizes.relax
  refine Realizes.observe ?_ (P.close a k)
  apply Realizes.rename
  apply Realizes.unused
  apply Realizes.unused
  apply Realizes.shrink
  exact (P.raw_realizes L p S hm hκ hD hJ hc hs a k (a+1) _ (by omega) he).footprint
    (exposed_sub a k)

end Pattern
end CoulombDynamics.Leaf
