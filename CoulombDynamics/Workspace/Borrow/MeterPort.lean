module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.LoanWalk
public import CoulombDynamics.Uniform.Stream.PortRun

/-!
# Single-access implementations of loading, lending and returning

Each surrounding pass is a delayed sibling. Its construction never
receives the child program or its list of instructions.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Loader

open Execution Function.Embedding CoulombDynamics.Uniform CoulombDynamics.Partition
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 700000

variable {n S w m g t l a d : ℕ} {σ X R : Type} [Fintype σ] [Fintype X] [DecidableEq X]

variable [NeZero S] (order : σ ≃ Fin (Fintype.card σ)) (src : σ → Bits (Window.Position w))
    (s : Packed n σ → Routing.Guard X t) (f : Guide S w → Routing.Guard X l)
    (ht : 1 ≤ t) (B : ℕ)

def invokePort (hS : S ≤ 2^w) {q : Program (Window.Array S w m g ⊕ R)} (x : Walk S a d q)
    (y : Stream.Port x.code) :
    Stream.Port (invokeWalk order src s f ht B hS x).code :=
  (Stream.Port.defer fun _ => (circuitWalk order src s f ht B m g R hS).compile.code).surround
    (y.onWires worker)

end CoulombDynamics.Workspace.Borrow.Loader

namespace CoulombDynamics.Workspace.Borrow.Passes

open Execution CoulombDynamics.Uniform Routing.Passes

variable {n k h a m w t u r d C M : ℕ} {W I V X D A J R : Type}

variable [Fintype D] [Address D] [Fintype X] [DecidableEq X]

def passPort (p : Fin k × Bool ↪ Fin n) (l : Fin h ↪ Fin k) (e : Fin a ≃ D)
    (j : J ↪ Fin n) (hj : Apart j (subpairs p l)) (b : Fin a) (v : R ↪ Fin h)
    (s : Fin k → Routing.Guard X t) (w : ℕ) {q : Program (LocalBus J D X ⊕ R)}
    (x : Walk n r d q) (hk : k ≤ n) (hh : h ≤ n) (hw : k ≤ 2^w)
    (y : Stream.Port x.code) :
    Stream.Port (pass p l e j hj b v s w x hk hh hw).code :=
  let bank := Stream.Port.defer fun _ => (collect (bankFor p l e X t w) b hh).compile.code
  let nested := bank.surround (y.onWires (link p l e j b v X t w hj))
  let rows := Stream.Port.defer fun _ =>
    (((divide s w (Bool × D) hw).mono hk le_rfl le_rfl).embed (routeAt p D X t w a)).compile.code
  rows.surround nested

variable [Fintype I] [Address I] [Fintype V] [Address V]

def meterPort [DecidableEq I] (measure : I → V → Routing.Guard X m)
    (move : Fin (n/2) → Routing.Guard (X ⊕ Scores I w) t)
    (e : Fin a ≃ D) (b : Fin a)
    (hh : h ≤ n/2) (hu : u ≤ n/2) (hs : h+u ≤ n/2) (v : R ↪ Fin h)
    {q : Program (MeterBus n u D X I w ⊕ R)} (x : Walk n r d q)
    (hV : Fintype.card V ≤ C*n) (hI : Fintype.card I ≤ M) (hw : n/2 ≤ 2^w)
    (y : Stream.Port x.code) :
    Stream.Port (meter measure move e b hh hu hs v x hV hI hw).code :=
  let nested := passPort (completePairs n) (lastPairs hh) e (frontRows hu)
    (frontRows_apart hh hu hs) b v move w x (by omega) (by omega) hw y
  let mark := Stream.Port.defer fun _ =>
    ((monitor measure w hV hI).embed (counterAt n D I X (FrontPool t w a) m w)).compile.code
  mark.surround (nested.onWires (moreAt n D I X (FrontPool t w a) m w))

end CoulombDynamics.Workspace.Borrow.Passes
