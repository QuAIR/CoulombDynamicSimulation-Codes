module

public import CoulombDynamics.Leaf.WalkStage
public import CoulombDynamics.Leaf.Estimate

/-!
# A normalized address prediction from cached records

The output contains only the cached momenta, the updated path
address and the predicted phase and amplitude. A global configuration
witness is used solely in the correctness proof.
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

abbrev Path (z : FinalTime.Stage) (w n m q : ℕ) :=
  GroupPaths w q (Inner z m (bandsNeeded n m) q)

def request {w q : ℕ} {α : Type*} (a : GroupPaths w q α) : Request w q := ⟨a.1,a.2.1⟩

variable (z : FinalTime.Stage) {n m g b s q f W w : ℕ} {p : Parameters} {T : ℝ}
  (r : ScalarSample p T b) (h : 0 < r.beta)
  {V : Type} [DecidableEq V] (C : Catalog (Label n r.Replica) V) (e : Fin W ↪ V)
  (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 32 ≤ q) (hW : f*W ≤ 8*r.records n) (hw : W ≤ w)
  (hs : 8 ≤ s)

def deliver (s f : ℕ) (u δ t : ℝ) (x : Config n m g) (a : Path z w n m q) :
    Answer (Position q → Lattice) (Path z w n m q) :=
  let d := request a
  let P := Packet.unpack z a.2.2
  let L := d.focus C e
  let z' := cacheWalk z r h C e d P s f (u+δ*t) (L.velocity x) P.reel
  ⟨z'.data,d.address (P.view z) z'.address,(z'.polar.times δ).times 2⟩

include hs

theorem deliver_correct {u δ t : ℝ} (hi : Interval (z.span r h n m q) u δ)
    (ha : δ * rate z w m q ≤ 1/2) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (x : Config n m g) (a : Path z w n m q) :
    let L := (request a).focus C e
    let y := deliver z r h C e s f u δ t x a
    ∃ y' : Config n m g, Respects C.pack (((request a).selected W).map e) x y' ∧
      y.data = L.velocity y' ∧
      ((((family (g:=g) z r h C e hn hm hq hW hw).retime hi ha).select t ht).path.Estimate
        s q (x,a) (y',y.address) y.polar) := by
  let P := Packet.unpack z a.2.2
  obtain ⟨y,hy,hv,_,htr⟩ := stage_correct z r h C e hn hm hq hW hw hs (request a)
    P _ (hi.mem ht) x P.reel
  refine ⟨y,hy,hv,?_⟩
  have he : (request a).address (P.view z) P.reel = a := by
    simp only [Request.address,request,P,Packet.view_unpack,Prod.mk.eta]
  rw [he] at htr
  exact ((htr.factor δ).relax
    (mul_nonneg hi.span (family (g:=g) z r h C e hn hm hq hW hw).rate_nonneg)
      ha (by norm_num)).normalized

end Rates
end CoulombDynamics.Leaf
