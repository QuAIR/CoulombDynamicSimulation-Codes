module

public import CoulombDynamics.Uniform.Stream.TaggedIndex
public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.LoanWalk
public import CoulombDynamics.Workspace.Borrow.MarkedLoader
public import CoulombDynamics.Workspace.Borrow.LabelLoan

/-!
# Emitting the donor extraction and the color counts in place

A request at a selected donor uses one extraction circuit. A request
at the counter first selects the color and then one packed position.
The estimates on the unlabelled walk remain unchanged.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Passes

open Execution CoulombDynamics.Uniform Routing.Passes
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 700000

variable {n k h a m w t u r d C M c : ℕ} {W I V X D A J R : Type}

def collectMarked (B : Bank (Fin h) W a) (t : Fin a) (hh : h ≤ n) :
    Annotated 3 (collect B t hh).code :=
  Annotated.scanAt n (fun i : Fin h => borrow t (B.disjoint i))
    (fun _ => borrow_cost ..) (by simpa using hh) (fun i => borrow_labelled t (B.disjoint i))

variable [Fintype D] [Address D] [Fintype X] [DecidableEq X]

def passMarked (p : Fin k × Bool ↪ Fin n) (l : Fin h ↪ Fin k) (e : Fin a ≃ D)
    (j : J ↪ Fin n) (hj : Apart j (subpairs p l)) (b : Fin a) (v : R ↪ Fin h)
    (s : Fin k → Routing.Guard X t) (w : ℕ) {q : Program (LocalBus J D X ⊕ R)}
    (x : Walk n r d q) (hk : k ≤ n) (hh : h ≤ n) (hw : k ≤ 2^w)
    (hc : 3 ≤ c) (y : Marked c x.code) :
    Marked c (pass p l e j hj b v s w x hk hh hw).code :=
  let bank := (collectMarked (bankFor p l e X t w) b hh).compile.mono hc
  let nested := bank.surround (y.onWires (link p l e j b v X t w hj))
  let rows := ((divide_annotated s w (Bool × D) hw).embed (routeAt p D X t w a)).compile
  (rows.mono (by omega)).surround nested

variable [Fintype I] [Address I] [Fintype V] [Address V]

def monitorMarked (s : I → V → Routing.Guard X m) (w : ℕ)
    (hV : Fintype.card V ≤ C*n) (hI : Fintype.card I ≤ M) :
    Annotated 2 (monitor s w hV hI).code :=
  let f (i : I) := Code.onWires (countAt X m w i) (Routing.countCode w (s i))
  Annotated.eachAt f (n:=n) (r:=(C+1)*countRate m w)
    (fun i => ((count w (s i) hV).scale le_rfl).embed (countAt X m w i))
    (fun i => (count_annotated w (s i) hV).embed (countAt X m w i))

def meterMarked [DecidableEq I] (measure : I → V → Routing.Guard X m)
    (move : Fin (n/2) → Routing.Guard (X ⊕ Scores I w) t)
    (e : Fin a ≃ D) (b : Fin a)
    (hh : h ≤ n/2) (hu : u ≤ n/2) (hs : h+u ≤ n/2) (v : R ↪ Fin h)
    {q : Program (MeterBus n u D X I w ⊕ R)} (x : Walk n r d q)
    (hV : Fintype.card V ≤ C*n) (hI : Fintype.card I ≤ M) (hw : n/2 ≤ 2^w)
    (hc : 3 ≤ c) (y : Marked c x.code) :
    Marked c (meter measure move e b hh hu hs v x hV hI hw).code :=
  let nested := passMarked (completePairs n) (lastPairs hh) e (frontRows hu)
    (frontRows_apart hh hu hs) b v move w x (by omega) (by omega) hw hc y
  let mark := (monitorMarked measure w hV hI).embed (counterAt n D I X (FrontPool t w a) m w)
  (mark.compile.mono (by omega)).surround (nested.onWires (moreAt n D I X (FrontPool t w a) m w))

end CoulombDynamics.Workspace.Borrow.Passes
