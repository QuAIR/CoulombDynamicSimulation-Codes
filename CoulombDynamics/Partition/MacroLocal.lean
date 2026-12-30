module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.MacroCall
public import CoulombDynamics.Partition.ScratchAddress

/-!
# Local factories of the numerical printer

The only supplied program is the bounded window table. The load,
phase, inverse, recovery and leaf-transfer streams are the concrete
factories of the physical solver.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition

open Execution CoulombDynamics.Uniform Macro

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

namespace Macro

variable {D : Type} {p : Procedure D} {i j : ℕ}

def localPart (x : Visit i j p.program) (a : Address p.Aux) : Part D :=
  Part.atom a.key x.code

theorem local_links (r : Job → Stream Line) (x : Visit i j p.program) (a : Address p.Aux) :
    Links r (localPart x a) x.code :=
  Links.atom r _ _

end Macro

namespace Window.Driver

open Schedule ColorWord Dispatch.Costs
open scoped Classical

variable {N Q P S R w H m g d warm z i j k : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w)

def rowOrder (S w m g : ℕ) : Array S w m g ≃ Fin (Address.extent (Array S w m g)) :=
  Address.key

def childFrame [NeZero S] (hw : S ≤ 2^w) (hr : R ≤ S) (warm z : ℕ) :
    Macro.Part (Register N Q P S w m g) :=
  Part.send (Address.key (X:=Fin S × Dispatch.Output Q w)) (rowOrder R w m g)
    warm R z
    (localPart (Dispatch.loadVisit C.room hw hr C.modes C.grid)
      (loadAddress N Q P R m g hw))
    (Dispatch.phaseVisit C.room S R m g).code

def wrapper (hS : 0 < S) (u v : Macro.Part (Register N Q P S w m g)) :
    Macro.Part (Array S w m g) :=
  let a := C.room
  let p := Part.recovery (wakeVisit a S m g hS false).code
    (pulseVisit a S m g hS true false).code (pulseVisit a S m g hS false true).code
    (wakeVisit a S m g hS true).code u v
  ((localPart (openVisit a S m g hS) (headAddress Q S w)).bracket p).allocate
    (Address.key (X:=Keys N Q P S))

def leaves (hS : 0 < S) (hs : S ≤ 2*N) : Macro.Part (Array S w m g) :=
  localPart (LeafTransfer.visit C.room leaf C.length (C.small hs) hS C.modes C.grid)
    (leafAddress Q S w m g (leaf H))

variable {r : Job → Stream Line}

theorem childFrame_links [NeZero S] (hw : S ≤ 2^w) (hr : R ≤ S)
    {p : Procedure (Array R w m g)} (x : Visit i j p.program)
    (h : Child r warm R z (rowOrder R w m g) x.code) :
    Links r (C.childFrame hw hr warm z)
      (Dispatch.callVisit C.room hw hr C.modes C.grid x).code :=
  h.send (Address.key (X:=Fin S × Dispatch.Output Q w))
    (local_links r (Dispatch.loadVisit C.room hw hr C.modes C.grid)
      (loadAddress N Q P R m g hw))
    (Dispatch.phaseVisit C.room S R m g).code

theorem wrapper_links (hS : 0 < S) {u v : Macro.Part (Register N Q P S w m g)}
    {p q : Procedure (Register N Q P S w m g)}
    (x : Visit i j p.program) (y : Visit i k q.program)
    (hx : Links r u x.code) (hy : Links r v y.code) :
    Links r (C.wrapper hS u v) (nodeVisit C.room hS x y).code := by
  let a := C.room
  have h := Links.recovery (wakeVisit a S m g hS false)
    (pulseVisit a S m g hS true false) (pulseVisit a S m g hS false true)
    (wakeVisit a S m g hS true) x y hx hy
  exact ((local_links r (openVisit a S m g hS) (headAddress Q S w)).bracket h).allocate
    (Address.key (X:=Keys N Q P S))

theorem leaves_links (r : Job → Stream Line) (hS : 0 < S) (hs : S ≤ 2*N) :
    Links r (C.leaves hS hs)
      (LeafTransfer.visit C.room leaf C.length (C.small hs) hS C.modes C.grid).code :=
  local_links r (LeafTransfer.visit C.room leaf C.length (C.small hs) hS C.modes C.grid)
    (leafAddress Q S w m g (leaf H))

end Window.Driver
end CoulombDynamics.Partition
