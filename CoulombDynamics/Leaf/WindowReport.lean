module

public import CoulombDynamics.Leaf.WindowSlice

/-!
# The loaded window implements the local ticketed channel

For a fixed exterior state the channel estimate restricts to
the active electronic subsystem. The uniform raw circuit is
then checked against its reverse by complementing only the
direction bits.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}


namespace WindowSpec

variable {V : Type} [DecidableEq V] {W slots den R a : ℕ} {u δ : ℝ}
  (C : Catalog (Label n r.Replica) V) (e : Fin W ↪ V)

set_option maxHeartbeats 800000
variable {den : ℕ} {h : 0 < r.beta}
  (index : V → ℕ) (hslots : W ≤ slots) (hS : slots ≤ w)
  (hp : 0 < slots) (hr : W < 2^R) (hd : den < 2^R)
  (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 32 ≤ q) (hW : den*W ≤ 8*r.records n)
  (hs : 8 ≤ s) (hi : Interval (z.span r h n m q) u δ)
  (ha : δ * Rates.rate z w m q ≤ 1/2)
  (outside : Rest C e m g) {A : RawScheme (Branch.WindowData.Port z n m g q w d s R) a}

def localFamily :=
  ((family z r h C e hn hm hq hW (hslots.trans hS)).retime hi ha).slice (split C e m g) outside

def stamp (m g den R : ℕ) (i : Fin (2^d)) :=
  (code C e index hslots hS den R m g).trans (Query.stamp _ (digits d i.val))

include hp hr hd hs in
theorem reports (hA : Branch.WindowData.Works h u δ A) (i : Fin (2^d)) :
    A.Reports s q
      ((localFamily C e hslots hS hn hm hq hW hi ha outside).select _ (unit_mesh_mem i.isLt)).path
      (packBits (stamp C e index hslots hS m g den R i)
        (parse z m (bandsNeeded n m) q s w)) := by
  intro x v
  let o := split C e m g
  let z₀ := o.symm (x,outside)
  let u₀ := i.val * Grid.mesh 1 d
  let a₀ := deliver z r h C e s den u δ u₀ z₀ v
  obtain ⟨y,hy,hv,htr⟩ := deliver_correct z r h C e hn hm hq hW (hslots.trans hS)
    hs hi ha (unit_mesh_mem i.isLt) z₀ v
  have he : (o y).2 = outside := (same_rest C e hy).trans
    (congrArg Prod.snd (o.apply_symm_apply _))
  have hx : (o z₀).1 = x := congrArg Prod.fst (o.apply_symm_apply _)
  refine ⟨((o y).1,a₀.address),a₀.polar,Channel.Estimate.slice o outside
    (u:=(x,v)) htr he,?_⟩
  intro j
  have hh := hA (branch C e den z₀ i j v)
    (storage C e index hslots hS den z₀ i j v hp hr hd) y ⟨hy,hv⟩
  rw [storage_array,storage_array] at hh
  change A.Displays s j.val
    ((branch C e den z₀ i j v).first (code C e index hslots hS den R m g x))
    ((branch C e den z₀ i j v).last h u δ (code C e index hslots hS den R m g (o y).1))
    a₀.polar
  rw [← hx]
  exact hh

end WindowSpec
end CoulombDynamics.Leaf
