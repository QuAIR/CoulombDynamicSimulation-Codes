module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.ProcedureSources
public import CoulombDynamics.Partition.DispatchSetup
public import CoulombDynamics.Partition.SmallProcedure

/-!
# Gate origins for every local stage of a physical tree
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Workspace Workspace.Routing Execution CoulombDynamics.Uniform
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

namespace Bank

variable {I W : Type} [Fintype I] [Address I] {p : I → Program W}

theorem array_sourced (h : ∀ i, Program.Sourced (p i)) : Program.Sourced (array p) :=
  Program.Sourced.flatMap _ h

theorem together_sourced (h : ∀ i, Program.Sourced (p i)) : Program.Sourced (together p) :=
  array_sourced (p := programs p) (fun i => (h i).onWires _)

theorem across_sourced (D I : Type) [Fintype I] [Address I] {a : Program W} (h : Program.Sourced a) :
    Program.Sourced (across D I a) :=
  (together_sourced (p := fun _ : I => a) (fun _ => h)).onWires _

end Bank

namespace Window

open ColorWord ControlWord
open scoped Classical
set_option synthInstance.maxSize 8192

variable {N Q P S R w m g k : ℕ} {M : Type}

theorem LeafTransfer.procedure_sourced [Fintype M] [Address M] [DecidableEq M]
    {q : Program (LeafBus Q w m g ⊕ M)} (hq : Program.Sourced q) (S : ℕ) :
    (LeafTransfer.procedure S q).Sourced := by
  let t := Code.compile (LeafTransfer.transfer (LeafTransfer.plan S Q) w m g M)
  have ht : Program.Sourced t := Program.Sourced.compile _
  have hy := Bank.array_sourced (p := LeafTransfer.applyAt (LeafTransfer.levels S Q) S q)
    (fun i => hq.onWires _)
  exact (ht.append hy).append ht.inverse

namespace Dispatch

theorem load_sourced (m g : ℕ) (p : Plan N Q P S w) (e : Pads k S R) :
    (load m g p e).Sourced := by
  have hx : (write (R := R) m g p).Sourced := Procedure.Sourced.readInto p _
  have hy : (forms m g e N Q P w).Sourced := (Program.Sourced.compile _).onWires _
  have hz : (parcels m g e N Q P w).Sourced := (Program.Sourced.compile _).onWires _
  exact (hx.serial hy).serial hz

theorem sign_sourced (N Q P S R w m g : ℕ) :
    Program.Sourced (signList N Q P S R w m g) :=
  (Bank.together_sourced (p := fun _ : Fin S => Code.compile (Wall.phase (innerCount Q+1)))
    (fun _ => Program.Sourced.compile _)).onWires _

theorem call_sourced [NeZero S] (N Q P : ℕ) (hs : S ≤ 2^w)
    {c : Procedure (Array R w m g)} (hc : c.Sourced) : (call N Q P hs c).Sourced := by
  have hk : (kernel m g N Q P S c).Sourced :=
    (hc.place childPort).serial (Procedure.Sourced.quick (sign_sourced _ _ _ _ _ _ _ _))
  exact ((load_sourced m g (plan N Q P w R hs) (pads S R)).bracket hk).allocate

end Dispatch

theorem wake_sourced (N P S w m g : ℕ) (hQ : 4 ≤ Q) (b : Bool) :
    Program.Sourced (wake N P S w m g hQ b) :=
  Bank.across_sourced _ _ (Program.Sourced.compile _)

theorem pulse_sourced (N P S w m g : ℕ) (hQ : 4 ≤ Q) (b c : Bool) :
    Program.Sourced (pulse N P S w m g hQ b c) :=
  Bank.across_sourced _ _ (Program.Sourced.compile _)

theorem nodeStage_sourced (hQ : 4 ≤ Q) {p q : Procedure (Register N Q P S w m g)}
    (hp : p.Sourced) (hq : q.Sourced) : (nodeStage hQ p q).Sourced := by
  have hu : (Head.openAll N Q P S w m g).Sourced := Procedure.Sourced.readInto _ _
  have hv : (rounds hQ p q).Sourced := Procedure.Sourced.recovery
    (wake_sourced _ _ _ _ _ _ hQ false) (pulse_sourced _ _ _ _ _ _ hQ true false)
    (pulse_sourced _ _ _ _ _ _ hQ false true) (wake_sourced _ _ _ _ _ _ hQ true) hp hq
  exact (hu.bracket hv).allocate

end Window

end CoulombDynamics.Partition
