module

public import CoulombDynamics.Leaf.WalkGroup

/-!
# Correctness of cached walks for physical families

The same input convention handles all three stages. Every selector
preserves spin and all spectator records, even when the score is zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace Rates
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable (z : FinalTime.Stage) {n m g b s q f W w : ℕ} {p : Parameters} {T : ℝ}
  (r : ScalarSample p T b) (h : 0 < r.beta)
  {V : Type} [DecidableEq V] (C : Catalog (Label n r.Replica) V) (e : Fin W ↪ V)
  (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 32 ≤ q) (hW : f*W ≤ 8*r.records n) (hw : W ≤ w)
  (hs : 8 ≤ s)

def cacheWalk (d : Request w q) (P : Packet m (bandsNeeded n m) q)
    (s f : ℕ) (t : ℝ) :=
  d.walk W f (P.run z (d.focus C e) s (r.box h) r.table r.kappa t)

include hs

theorem stage_correct (d : Request w q) (P : Packet m (bandsNeeded n m) q)
    (t : ℝ) (ht : t ∈ Set.Icc 0 (z.span r h n m q)) :
    Walk.Realizes (d.focus C e) (cacheWalk z r h C e d P s f t)
      ((family (g:=g) z r h C e hn hm hq hW hw).select t ht)
      (d.address (P.view z)) (Set.Ico 0 q) s q := by
  have hN : 1 ≤ recordCount n r.Replica := le_trans (by decide) (r.coarse.size_lower hn)
  have hJ := bandsNeeded_pos n m
  have hc := energy_coverage (n:=n) (m:=m) (g:=g) r.kappa_nonneg r.kappa_bound
    (chosenScale_ge hN hJ m q)
  let : DecidableEq (Token m (bandsNeeded n m) q) :=
    fun a b => Classical.propDecidable (a = b)
  cases z with
  | bare =>
    simp only [family,Catalog.bareFamily,Catalog.bare,cacheWalk]
    apply d.realizes C
    apply Walk.Realizes.cast
    have hv := Walk.direct_correct (g:=g) (d.focus C e) (r.box h) r.table hm hN hs
      r.kappa t (fetch P.pattern.pair 0 1)
    exact (hv.mono (by omega : 1 ≤ q)).footprint
      (fun i hi => by obtain rfl : i = 0 := hi; exact ⟨le_rfl,by omega⟩)
  | rotation =>
    simp only [family,Catalog.rotationFamily,Catalog.rotation,cacheWalk]
    apply d.realizes C
    apply Walk.Realizes.cast
    exact P.pattern.rotation_correct (d.focus C e) (r.box h) r.table hm
      (r.box_window h) hN hq hJ hc hs ht P.order
  | central =>
    simp only [family,Catalog.centralFamily,Catalog.central,cacheWalk]
    apply d.realizes C
    apply Walk.Realizes.cast
    exact P.pattern.central_correct (d.focus C e) (r.box h) r.table hm
      (r.box_window h) hN hq hJ hc hs t P.order

end Rates
end CoulombDynamics.Leaf
