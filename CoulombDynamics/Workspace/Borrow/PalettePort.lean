module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.PaletteWalk
public import CoulombDynamics.Uniform.Stream.PortRun

/-!
# Selecting exactly one direction, interpolation node and color

The outer numerical driver visits one nested window access at a time.
The three amplification passes use the same port in both directions.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Passes

open Execution CoulombDynamics.Uniform CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000

variable {W V A S : Type} {n K B Q M r d m g q : ℕ}

def seriesPort (l : List V) (f : V → Program W) (x : ∀ i, Walk n r d (f i))
    (p : ∀ i, Stream.Port (x i).code) :
    Stream.Port (seriesWalk l f x).code :=
  (Stream.Port.loop (n:=l.length) (f:=fun i => (x (l.get i)).code.reverse)
    (fun i => (p (l.get i)).reverse)).reverse

def palettePort {b : Fin K → ℕ} [∀ i, NeZero (b i)]
    (f : (i : Fin K) → ZMod (b i) → Program W)
    (x : ∀ i j, Walk n r d (f i j)) (h : ∀ i, b i ≤ M)
    (p : ∀ i j, Stream.Port (x i j).code) : Stream.Port (palette f x h).code :=
  seriesPort (Address.entries _)
    (fun i => series (f i) (Address.entries _))
    (fun i => (seriesWalk (Address.entries _) _ (x i)).mono le_rfl
      (Nat.succ_le_succ (Nat.mul_le_mul_right r
        (show ((Address.entries _) : List (ZMod (b i))).length ≤ M by simpa [ZMod.card] using h i)))
      le_rfl)
    (fun i => seriesPort (Address.entries _) _ (x i) (p i))

variable [Fintype S] [Address S] [DecidableEq S] [DecidableEq A]

def recoverPort (hB : 2 ≤ B) (hK : 0 < K) {u : SeedProgram n m g A S K}
    (x : Walk n r d u) (z : Stream.Port x.code) : Stream.Port (recover hB hK x).code :=
  let D := Wires n (RecordWires m g) A
  let t := (SignalPlan.outer hB hK).segments D S
  let y := (z.onWires (signalAt n _ A S K)).append
    (Stream.Port.defer fun _ => (Walk.leaf n (SignalPlan.phase_length D S K)).compile.code)
  let a := Stream.Port.defer fun _ => .leaf t.enter.gates
  let b := Stream.Port.defer fun _ => .leaf t.toInverse.gates
  let e := Stream.Port.defer fun _ => .leaf t.toLast.gates
  let f := Stream.Port.defer fun _ => .leaf t.leave.gates
  (a.append (y.append (b.append (y.inverse.append (e.append (y.append f)))))).onWires
    (finishAt n _ A S K)

def runPort [NeZero B] (D : Seed.BinaryField) (hQ : 4 ≤ Q) (hB : 64 ≤ B)
    (f : Plan D Q B q n m g A) (x : ∀ i j, Walk n r d (f i j))
    (p : ∀ i j, Stream.Port (x i j).code) : Stream.Port (runWalk D hQ hB f x).code :=
  let h := fun i : Fin (innerCount Q) => peak_le (B:=B) (by omega) (by decide : 2 ≤ 64) i
  recoverPort (B:=B) (by omega) (by have := innerCount_bounds hQ; omega)
    (palette (b:=fun i => colorNode B 64 i.val) f x h)
    (palettePort f x h p)

end CoulombDynamics.Workspace.Borrow.Passes
