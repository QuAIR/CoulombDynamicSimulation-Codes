module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Meter
public import CoulombDynamics.Workspace.Routing.PartitionWalk

/-!
# One row pass for the loan and one for each color counter

The activation flags are recomputed at each use. The only leaf of
the donor loop is the two-record extraction circuit. All records of
a counter pass and all donors share the same scratch within a pass.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Passes

open Execution CoulombDynamics.Uniform Routing.Passes
set_option synthInstance.maxSize 32768

variable {n k h a m w t u r d C M : ℕ} {W I V X D A J R : Type}

def donorRate (a : ℕ) := (125*a^2+86*a+4)+2

def collect (B : Bank (Fin h) W a) (t : Fin a) (hh : h ≤ n) :
    Walk n (donorRate a) 1 (B.collect t) :=
  Walk.pass n (Address.entries _) (fun i => borrow t (B.disjoint i))
    (fun _ => borrow_cost ..) (by simpa using hh)

def callRate (t w a r : ℕ) :=
  2*partitionRate t w (2*a) + (2*donorRate a+r+2) + 2

variable [Fintype D] [Address D] [Fintype X] [DecidableEq X]

def pass (p : Fin k × Bool ↪ Fin n) (l : Fin h ↪ Fin k) (e : Fin a ≃ D)
    (j : J ↪ Fin n) (hj : Apart j (subpairs p l)) (b : Fin a) (v : R ↪ Fin h)
    (s : Fin k → Routing.Guard X t) (w : ℕ) {q : Program (LocalBus J D X ⊕ R)}
    (x : Walk n r d q) (hk : k ≤ n) (hh : h ≤ n) (hw : k ≤ 2^w) :
    Walk n (callRate t w a r) (d+17) (call p l e j hj b v s w q) :=
  let bank := collect (bankFor p l e X t w) b hh
  let nested := bank.compile.surround (x.onWires (link p l e j b v X t w hj))
  let rows := ((divide s w (Bool × D) hw).mono hk le_rfl le_rfl).embed (routeAt p D X t w a)
  (rows.compile.surround nested).mono le_rfl (by
    have he : Fintype.card D = a := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
    rw [Fintype.card_prod,Fintype.card_bool,he]
    exact le_rfl) (by omega)

variable [Fintype I] [Address I] [Fintype V] [Address V]

def scoreRate (C M m w : ℕ) := M*((C+1)*countRate m w)+1

def monitor (s : I → V → Routing.Guard X m) (w : ℕ)
    (hV : Fintype.card V ≤ C*n) (hI : Fintype.card I ≤ M) :
    Walk n (scoreRate C M m w) 2 (countAll s w) :=
  let f (i : I) := Code.onWires (countAt X m w i) (Routing.countCode w (s i))
  (Walk.each (Address.entries _) f (fun i =>
    ((count w (s i) hV).scale le_rfl).embed (countAt X m w i))).mono le_rfl
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by simpa using hI))) le_rfl

def meterRate (C M m t w a r : ℕ) := 2*scoreRate C M m w + callRate t w a r + 2

def meter [DecidableEq I] (measure : I → V → Routing.Guard X m)
    (move : Fin (n/2) → Routing.Guard (X ⊕ Scores I w) t)
    (e : Fin a ≃ D) (b : Fin a)
    (hh : h ≤ n/2) (hu : u ≤ n/2) (hs : h+u ≤ n/2) (v : R ↪ Fin h)
    {q : Program (MeterBus n u D X I w ⊕ R)} (x : Walk n r d q)
    (hV : Fintype.card V ≤ C*n) (hI : Fintype.card I ≤ M) (hw : n/2 ≤ 2^w) :
    Walk n (meterRate C M m t w a r) (d+19)
      (metered measure move e b hh hu hs v q) :=
  let nested := pass (completePairs n) (lastPairs hh) e (frontRows hu)
    (frontRows_apart hh hu hs) b v move w x (by omega) (by omega) hw
  let mark := (monitor measure w hV hI).embed (counterAt n D I X (FrontPool t w a) m w)
  (mark.compile.surround (nested.onWires (moreAt n D I X (FrontPool t w a) m w))).mono
    le_rfl le_rfl (by omega)

end CoulombDynamics.Workspace.Borrow.Passes
