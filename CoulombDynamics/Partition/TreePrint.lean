module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.ProcedurePrint
public import CoulombDynamics.Partition.TransitPrint
public import CoulombDynamics.Partition.Driver

/-!
# Bounded descriptions for leaf transfers and both exchanges of a recursive call
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Workspace Workspace.Routing Execution CoulombDynamics.Uniform

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {z : ℕ}

namespace Bank

variable {I W : Type} [Fintype I] [Address I] {p : I → Program W}

theorem array_printable (h : ∀ i, Program.Printable z (p i)) :
    Program.Printable z (array p) :=
  Program.Printable.flatMap _ h

theorem together_printable (h : ∀ i, Program.Printable z (p i)) :
    Program.Printable z (together p) :=
  array_printable (p := programs p) (fun i => (h i).onWires _)

theorem across_printable (D I : Type) [Fintype I] [Address I] {a : Program W} (h : Program.Printable z a) :
    Program.Printable z (across D I a) :=
  (together_printable (p := fun _ : I => a) (fun _ => h)).onWires _

end Bank

theorem Wall.phase_any_width (n z : ℕ) : Code.Printable z (Wall.phase n) :=
  sweep_printable _ (fun _ => Code.Printable.cons (Pulse.Printable.sign _) Code.Printable.nil)

namespace Transit

variable {S T I D : Type} {w k : ℕ} [Fintype S] [Address S] [Fintype T] [Address T] [Fintype I] [Address I] [DecidableEq I]

theorem moveStage_printable (f : Ports S T I w ↪ D) (e : (S ⊕ T) ↪ Index (k+1)) (a : T → ℕ) :
    (moveStage f e a).Printable 2 :=
  (device_printable e a w I).compile.onWires _

end Transit

namespace Window

open ColorWord ControlWord
open scoped Classical
set_option synthInstance.maxSize 8192

variable {N Q P S R w m g k : ℕ} {M : Type}

theorem LeafTransfer.transfer_printable (e : LeafTransfer.Plan k S Q) (w m g : ℕ) (M : Type) :
    Code.Printable 2 (LeafTransfer.transfer e w m g M) :=
  (((Parallel.clean_printable (LeafKey.program Q S w)).onWires LeafTransfer.probe).mono
    (by decide : 1 ≤ 2)).append
      ((Transit.device_printable e flat (2*w) (Row w m g)).onWires LeafTransfer.channel)

theorem LeafTransfer.procedure_printable [Fintype M] [Address M] [DecidableEq M]
    {q : Program (LeafBus Q w m g ⊕ M)} (hq : Program.Printable z q) (hz : 2 ≤ z) (S : ℕ) :
    (LeafTransfer.procedure S q).Printable z := by
  have ht := ((LeafTransfer.transfer_printable (LeafTransfer.plan S Q) w m g M).mono hz).compile
  have hy := Bank.array_printable (p := LeafTransfer.applyAt (LeafTransfer.levels S Q) S q)
    (fun i => hq.onWires _)
  exact (ht.append hy).append ht.inverse

namespace Dispatch

theorem load_printable (m g : ℕ) (p : Plan N Q P S w) (e : Pads k S R) :
    (load m g p e).Printable 2 := by
  have hx : (write (R := R) m g p).Printable 2 := Procedure.Printable.readInto p _ (by decide)
  have hy : (forms m g e N Q P w).Printable 2 := Transit.moveStage_printable formPort e Fin.val
  have hz : (parcels m g e N Q P w).Printable 2 := Transit.moveStage_printable parcelPort e Fin.val
  exact (hx.serial hy).serial hz

theorem sign_printable (N Q P S R w m g z : ℕ) :
    Program.Printable z (signList N Q P S R w m g) :=
  (Bank.together_printable (p := fun _ : Fin S => Code.compile (Wall.phase (innerCount Q+1)))
    (fun _ => (Wall.phase_any_width _ z).compile)).onWires _

theorem call_printable [NeZero S] (N Q P : ℕ) (hs : S ≤ 2^w) (hz : 2 ≤ z)
    {c : Procedure (Array R w m g)} (hc : c.Printable z) :
    (call N Q P hs c).Printable z := by
  have hk : (kernel m g N Q P S c).Printable z :=
    (hc.place childPort).serial (Procedure.Printable.quick (sign_printable _ _ _ _ _ _ _ _ _))
  exact (((load_printable m g (plan N Q P w R hs) (pads S R)).mono hz).bracket hk).allocate

end Dispatch

end Window

end CoulombDynamics.Partition
