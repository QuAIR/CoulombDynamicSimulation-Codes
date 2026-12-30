module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.MarkedOutput
public import CoulombDynamics.Partition.MacroBounded

/-!
# From the local source readers to a synchronized tree cursor

The assembly uses the same frame sizes, branch guards, offsets and
identity-on-empty behavior as the numerical program. The source cursor
operates for every radix, including in reverse.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution Macro ColorWord Schedule CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {N Q P S R w H m g z : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w)

structure LocalLabels (z : ℕ) where
  leaves : ∀ S (hS : 0 < S) (hs : S ≤ 2*N), Marked z
    (LeafTransfer.visit C.room leaf C.length (C.small hs) hS C.modes C.grid).code
  load : ∀ S R [NeZero S] (hw : S ≤ 2^w) (hr : R ≤ S),
    Marked z (Dispatch.loadVisit C.room hw hr C.modes C.grid).code
  phase : ∀ S R [NeZero S], Marked z (Dispatch.phaseVisit C.room S R m g).code
  heads : ∀ S (hS : 0 < S), Marked z (openVisit C.room S m g hS).code
  wake : ∀ S (hS : 0 < S) b, Marked z (wakeVisit C.room S m g hS b).code
  pulse : ∀ S (hS : 0 < S) b c, Marked z (pulseVisit C.room S m g hS b c).code

namespace LocalLabels

variable {C} (a : C.LocalLabels z)

def loader [NeZero S] (hw : S ≤ 2^w) (hr : R ≤ S) (warm size : ℕ) :
    MarkedPart z (C.childFrame hw hr warm size) :=
  MarkedPart.send (Address.key (X:=Fin S × Dispatch.Output Q w)) (rowOrder R w m g)
    warm R size
    (MarkedPart.fromVisit (Dispatch.loadVisit C.room hw hr C.modes C.grid)
      (loadAddress N Q P R m g hw) (a.load S R hw hr)) (a.phase S R)

def wrap {p q : Macro.Part (Register N Q P S w m g)} (hS : 0 < S)
    (x : MarkedPart z p) (y : MarkedPart z q) :
    MarkedPart z (C.wrapper hS p q) :=
  let r := MarkedPart.recovery (a.wake S hS false)
    (a.pulse S hS true false) (a.pulse S hS false true) (a.wake S hS true) x y
  ((MarkedPart.fromVisit (openVisit C.room S m g hS)
      (headAddress Q S w) (a.heads S hS)).bracket r).allocate
    (Address.key (X:=Keys N Q P S))

def node (d warm : ℕ) (hS : 0 < S) (hs : S ≤ 2*N) :
    MarkedPart z (C.nodeFrame d warm hS hs) :=
  letI : NeZero S := ⟨hS.ne'⟩
  let hw := (C.small hs).le
  let x := a.loader hw (nextF_le Q warm S) (warm-1) (C.widthAt d (warm-1) (nextF Q warm S))
  let y := a.loader hw (nextI_le Q warm S) (warm-1) (C.widthAt d (warm-1) (nextI Q warm S))
  (MarkedPart.fromVisit (LeafTransfer.visit C.room leaf C.length (C.small hs) hS C.modes C.grid)
    (leafAddress Q S w m g (leaf H)) (a.leaves S hS hs)).serial
    (a.wrap hS x y)

def panel (d : ℕ) (j : Job) : Panel z (C.fixed d j) := by
  unfold fixed
  split
  · rename_i h
    split
    · exact Panel.empty z
    exact (a.node d j.warm h.1 h.2).panel _ _
  exact Panel.empty z

def rootReader (u : Overhead) (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H) :
    Stream.Port (Macro.compose a.panel (treeDepth Q N) (start S w m g)) where
  ask B rev k :=
    returnLabels a.panel B (C.boundedPath u S B rev k)
  correct B rev k := by
    rw [C.boundedPath_eq u hS hs hv]
    exact (atRoot a.panel (treeDepth Q N) (start S w m g)).correct B rev k

def paired (u : Overhead) (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H) :
    Marked z (C.walk u hS hs hv).code :=
  let j := start S w m g
  let out := a.rootReader u hS hs hv
  let ht : C.listing S = (C.walk u hS hs hv).code.map (stamp address) :=
    (C.typed_spec u hS hs hv).2.2.symm
  restoreTags out ((compose_decode a.panel (treeDepth Q N) j).trans ht)
    (.inl (⟨0,hS⟩,.inl (.inl ()))) (decodeLine u H w m g hS) (decode_stamp u hS)

end LocalLabels
end CoulombDynamics.Partition.Window.Driver
