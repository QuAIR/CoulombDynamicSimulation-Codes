module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.PrintLoader
public import CoulombDynamics.Workspace.Borrow.PrintLoan
public import CoulombDynamics.Workspace.Borrow.PaletteProgram
public import CoulombDynamics.Workspace.Borrow.Listing

/-!
# The borrowed palette preserves the child description bound

The two routing levels use predicates. The child circuit itself is
relabelled, without controlling all its gates by that predicate.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1200000

variable {n k S m g Q B q w h a c : ℕ} {σ W : Type}

theorem Listing.map_printable {D A : Type} (k : ℕ) (ord : Fin n ↪ Fin n)
    {p : Program (Wires n D A)} (hp : Program.Printable c p) :
    Program.Printable c (mapProgram k ord p) :=
  hp.onWires (number D A (rename k ord)).toEmbedding

theorem sandwich_printable {p : Code W} {u : Program W} (hp : Code.Printable c p)
    (hu : Program.Printable c u) : Program.Printable c (sandwich (Code.compile p) u) :=
  (hp.compile.append hu).append hp.compile.inverse

theorem countAll_printable {X I V : Type} [Fintype X] [DecidableEq X] [Fintype V] [Address V] [Fintype I] [Address I]
    (s : I → V → Routing.Guard X m) (w : ℕ) :
    Code.Printable 2 (countAll s w) :=
  sweep_printable _ (fun i => (Routing.countCode_printable w (s i)).onWires _)

theorem Payload.plan_printable [Fintype σ] [Address σ] [NeZero S] [NeZero B] (A : Payload n m g w σ)
    (D : Seed.BinaryField) (hB : 64 ≤ B) (z : Packed n σ → D.carrier)
    (hm : 1 ≤ m) (hS : S ≤ n/2) (hh : h ≤ n/2) (hs : h+S ≤ n/2)
    (hp : borrowSize D Q q B w m g S a ≤ h)
    {p : Program (Window.Array S w m g ⊕ Fin a)} (hc : 3 ≤ c) (hq : Program.Printable c p)
    (i : Fin (innerCount Q)) (j : ZMod (colorNode B 64 i.val)) :
    Program.Printable c (A.plan D hB z hm hS hh hs hp p i j) := by
  have hc' : 2 ≤ c := by omega
  simp only [Payload.plan,Payload.loan,metered,markedCall,call,Bank.invoke,Payload.layer,
    Loader.invoke]
  apply Program.Printable.onWires
  apply sandwich_printable
  · exact ((countAll_printable _ _).onWires _).mono hc'
  apply Program.Printable.onWires
  apply sandwich_printable
  · exact ((Routing.partition_printable _ _ _).onWires _).mono hc'
  apply sandwich_printable
  · exact (Bank.collect_printable _ _).mono hc
  apply Program.Printable.onWires
  apply sandwich_printable
  · exact (Loader.circuit_printable _ _ _ _ _ _ _ _ _).mono hc'
  exact hq.onWires _

end CoulombDynamics.Workspace.Borrow
