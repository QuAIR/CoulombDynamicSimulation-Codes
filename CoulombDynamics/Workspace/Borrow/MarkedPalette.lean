module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.PaletteWalk
public import CoulombDynamics.Uniform.Stream.TaggedIndex
public import CoulombDynamics.Uniform.Coefficients.Labelled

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

variable {W V A S : Type} {n K B Q M r d m g q c : ℕ}

def seriesMarked [Fintype V] [Address V] (f : V → Program W) (x : ∀ i, Walk n r d (f i))
    (p : ∀ i, Marked c (x i).code) :
    Marked c (seriesWalk (Address.entries V) f x).code :=
  (Marked.indexed (f:=fun i => (x i).code.reverse) (fun i => (p i).reverse)).reverse

def paletteMarked {b : Fin K → ℕ} [∀ i, NeZero (b i)]
    (f : (i : Fin K) → ZMod (b i) → Program W)
    (x : ∀ i j, Walk n r d (f i j)) (h : ∀ i, b i ≤ M)
    (p : ∀ i j, Marked c (x i j).code) : Marked c (palette f x h).code :=
  seriesMarked
    (fun i => series (f i) (Address.entries _))
    (fun i => (seriesWalk (Address.entries _) _ (x i)).mono le_rfl
      (Nat.succ_le_succ (Nat.mul_le_mul_right r
        (show ((Address.entries _) : List (ZMod (b i))).length ≤ M by simpa [ZMod.card] using h i)))
      le_rfl)
    (fun i => seriesMarked _ (x i) (p i))

variable [Fintype S] [Address S] [DecidableEq S] [DecidableEq A]

def recoverMarked (hc : SignalPlan.outerWidth B K ≤ c) (hB : 2 ≤ B) (hK : 0 < K) {u : SeedProgram n m g A S K}
    (x : Walk n r d u) (z : Marked c x.code) : Marked c (recover hB hK x).code :=
  let D := Wires n (RecordWires m g) A
  let phase := (SignalPlan.phase_labelled D S K).mono ((Nat.le_add_left _ _).trans hc)
  let y := (z.onWires (signalAt n _ A S K)).append (Annotated.leaf phase).compile
  let a := Marked.leaf ((SignalPlan.outer_start_labelled hB hK D S false).mono hc).compile
  let b := Marked.leaf ((SignalPlan.outer_reflect_labelled hB hK D S true false).mono hc).compile
  let e := Marked.leaf ((SignalPlan.outer_reflect_labelled hB hK D S false true).mono hc).compile
  let f := Marked.leaf ((SignalPlan.outer_start_labelled hB hK D S true).inverse.mono hc).compile
  (a.append (y.append (b.append (y.inverse.append (e.append (y.append f)))))).onWires
    (finishAt n _ A S K)

def runMarked [NeZero B] (D : Seed.BinaryField) (hQ : 4 ≤ Q) (hB : 64 ≤ B)
    (f : Plan D Q B q n m g A) (x : ∀ i j, Walk n r d (f i j))
    (hc : SignalPlan.outerWidth B (innerCount Q) ≤ c)
    (p : ∀ i j, Marked c (x i j).code) : Marked c (runWalk D hQ hB f x).code :=
  let h := fun i : Fin (innerCount Q) => peak_le (B:=B) (by omega) (by decide : 2 ≤ 64) i
  recoverMarked (B:=B) hc (by omega) (by have := innerCount_bounds hQ; omega)
    (palette (b:=fun i => colorNode B 64 i.val) f x h)
    (paletteMarked f x h p)

end CoulombDynamics.Workspace.Borrow.Passes
