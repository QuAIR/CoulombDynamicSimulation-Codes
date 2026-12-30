module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Execution.Source
public import CoulombDynamics.Workspace.Borrow.Top
public import CoulombDynamics.Workspace.Borrow.Listing

/-!
# Source instructions of the borrowed-space circuit

The wire renaming is applied directly to each source instruction. The
three visits to the child programs also preserve source instructions
when they are inverted during uncomputation.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open CoulombDynamics.Frame (GeneratorTable)
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1500000

theorem Listing.map_sourced {n : ℕ} {D A : Type} (k : ℕ) (ord : Fin n ↪ Fin n)
    {p : Program (Wires n D A)} (hp : Program.Sourced p) :
    Program.Sourced (mapProgram k ord p) :=
  hp.onWires (number D A (rename k ord)).toEmbedding

theorem sandwich_sourced {W : Type} {p : Code W} {q : Program W} (hq : Program.Sourced q) :
    Program.Sourced (sandwich (Code.compile p) q) :=
  ((Program.Sourced.compile p).append hq).append (Program.Sourced.compile p).inverse

theorem signal_sourced {D S : Type} [Fintype S] [Address S] [DecidableEq S] [DecidableEq D]
    {K : ℕ} (L : SignalPlan K) {F I : Timed (SignalPlan.Bank D S K)}
    (hf : Program.Sourced F.gates) (hi : Program.Sourced I.gates) :
    Program.Sourced (L.circuit F I).gates := by
  simp only [SignalPlan.circuit,SignalPlan.segments,Surround.fill,Timed.serial,
    Timed.reverse,Timed.sequential]
  exact (Program.Sourced.compile _).append (hf.append ((Program.Sourced.compile _).append
    (hi.inverse.append ((Program.Sourced.compile _).append (hf.append (.compile _))))))

variable {n m g Q B K q : ℕ} {A : Type} [DecidableEq A]

theorem amplify_sourced {S : Type} [Fintype S] [Address S] [DecidableEq S] (hB : 2 ≤ B)
    (hK : 0 < K) {p : SeedProgram n m g A S K} (hp : Program.Sourced p) :
    Program.Sourced (amplify hB hK p) := by
  unfold amplify
  apply Program.Sourced.onWires
  unfold SignalPlan.outerCircuit
  apply signal_sourced <;> exact (hp.onWires _).append (.compile _)

theorem run_sourced [NeZero B] (D : Seed.BinaryField) (hQ : 4 ≤ Q) (hB : 64 ≤ B)
    (f : Plan D Q B q n m g A) (h : ∀ i j, Program.Sourced (f i j)) :
    Program.Sourced (run D hQ hB f) := by
  unfold run
  apply amplify_sourced
  unfold paletteCode series
  apply Program.Sourced.flatMap
  intro i
  exact Program.Sourced.flatMap _ (h i)

variable {S w a h : ℕ} {σ : Type} [Fintype σ] [Address σ] [DecidableEq σ]
    {F : GeneratorTable n m g σ} {T u d : ℝ}

theorem top_sourced [NeZero S] [NeZero B]
    (hf : Packable q T F) (hu : 0 ≤ u) (hd : u+d ≤ T)
    (order : σ ≃ Fin (Fintype.card σ)) (src : σ → Bits (Window.Position w))
    (blank : Model.Record m g)
    (D : Seed.BinaryField) (z : Packed n σ → D.carrier) (hQ : 4 ≤ Q) (hB : 64 ≤ B)
    (hm : 1 ≤ m) (hS : S ≤ n/2) (hh : h ≤ n/2) (hs : h+S ≤ n/2)
    (hp : borrowSize D Q q B w m g S a ≤ h)
    {p : Program (Window.Array S w m g ⊕ Fin a)} (hq : Program.Sourced p) :
    Program.Sourced (top hf hu hd order src blank D z hQ hB hm hS hh hs hp p) := by
  unfold top
  apply run_sourced
  intro i j
  simp only [Payload.plan,Payload.loan,metered,markedCall,call,Bank.invoke,Payload.layer,
    Loader.invoke]
  apply Program.Sourced.onWires
  apply sandwich_sourced
  apply Program.Sourced.onWires
  apply sandwich_sourced
  apply sandwich_sourced
  apply Program.Sourced.onWires
  apply sandwich_sourced
  exact hq.onWires _

end CoulombDynamics.Workspace.Borrow
