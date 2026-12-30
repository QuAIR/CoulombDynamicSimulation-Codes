module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Run
public import CoulombDynamics.Uniform.Stream.Pass
public import CoulombDynamics.Uniform.Stream.Surround

/-!
# A stream for all interpolation and palette selections

Interpolation and color loops both follow the reverse order of
the product. The same indexed subprogram is used for both forward
calls and the reverse pass through the complete palette.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Passes

open Execution CoulombDynamics.Uniform CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
set_option synthInstance.maxSize 65536

variable {W V A S : Type} {n K B Q M r d m g q : ℕ}

def seriesWalk (l : List V) (f : V → Program W) (x : ∀ i, Walk n r d (f i)) :
    Walk n (l.length*r+1) (d+1) (series f l) :=
  ((Walk.each l (fun i => (f i).reverse) (fun i => (x i).reverse)).reverse).cast (by
    simp [List.reverse_flatMap,Function.comp_def,series])

def paletteRate (K M r : ℕ) := K*(M*r+1)+1

def palette {b : Fin K → ℕ} [∀ i, NeZero (b i)]
    (f : (i : Fin K) → ZMod (b i) → Program W)
    (x : ∀ i j, Walk n r d (f i j)) (h : ∀ i, b i ≤ M) :
    Walk n (paletteRate K M r) (d+2) (paletteCode f) :=
  (seriesWalk (Address.entries _)
    (fun i => series (f i) (Address.entries _))
    (fun i => (seriesWalk (Address.entries _) _ (x i)).mono le_rfl
        (Nat.succ_le_succ (Nat.mul_le_mul_right r (show ((Address.entries _) : List (ZMod (b i))).length ≤ M by simpa [ZMod.card] using h i))) le_rfl)).mono
    le_rfl (by simp [paletteRate]) le_rfl

variable [Fintype S] [Address S] [DecidableEq S] [DecidableEq A]

def signalRate (c K r : ℕ) :=
  let R := r+(25*(K+1)+1)+1
  Walk.recoverRate (26*(c+K)+86) R R

def recover (hB : 2 ≤ B) (hK : 0 < K) {u : SeedProgram n m g A S K} (x : Walk n r d u) :
    Walk n (signalRate (Fintype.card S) K r) (d+7) (amplify hB hK u) :=
  let D := Wires n (RecordWires m g) A
  let p := SignalPlan.withSign (bundle n m g A S K u)
  let y : Walk n (r+(25*(K+1)+1)+1) (d+1) p.gates :=
    ((x.onWires (signalAt n _ A S K)).append
      (Walk.leaf n (SignalPlan.phase_length D S K)).compile).mono le_rfl le_rfl (by omega)
  ((Walk.recover _ ((SignalPlan.outer hB hK).segments_work D S) (F:=p) (J:=p) y y).onWires
    (finishAt n _ A S K)).mono le_rfl le_rfl (by omega)

def runRate (c K M r : ℕ) := signalRate c K (paletteRate K M r)

def runWalk [NeZero B] (D : Seed.BinaryField) (hQ : 4 ≤ Q) (hB : 64 ≤ B)
    (f : Plan D Q B q n m g A) (x : ∀ i j, Walk n r d (f i j)) :
    Walk n (runRate (2*Q*(q+1)*D.digits) (innerCount Q) (outerColors B Q) r)
      (d+9) (run D hQ hB f) :=
  (recover (B:=B) (by omega) (by have := innerCount_bounds hQ; omega)
    (palette (b:=fun i => colorNode B 64 i.val) f x
      (fun i => peak_le (by omega) (by decide) i))).mono le_rfl (by
        rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
        exact le_rfl) le_rfl

end CoulombDynamics.Workspace.Borrow.Passes
