module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.MeterWalk
public import CoulombDynamics.Workspace.Borrow.LoadWalk
public import CoulombDynamics.Workspace.Borrow.PaletteProgram

/-!
# Physical paired loan as an indexed stream

The child solver is supplied as a stream certificate. Each color
invokes this child once with an address transformation. Neither the
child list nor the full collection of controls is a local leaf.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Passes

open Execution CoulombDynamics.Uniform CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 650000

variable {n S m g a h Q P K M b q B w C r d : ℕ} {σ : Type} [Fintype σ] [Address σ]

def colorRate (C B M w c x t l r : ℕ) :=
  meterRate C M x t w c (Loader.invokeRate B t l w c r)

def branchRate (D : Seed.BinaryField) (Q P K M w c B C r : ℕ) :=
  colorRate C B M w c (testCost D Q P)
    (filterCost D Q P K w M) (commandCost K w M) r

variable [NeZero S] (A : Payload n m g w σ) (D : Seed.BinaryField)
  (z : Packed n σ → D.carrier) (hm : 1 ≤ m) (hu : S ≤ n/2)
  (hh : h ≤ n/2) (hs : h+S ≤ n/2)

def branch [NeZero b] (hb : b ≤ M) (i : Fin K) (j : ZMod b)
    (hp : bitBudget D Q P K M w (Fintype.card (RecordWires m g)) S a ≤ h) (B : ℕ)
    {p : Program (Window.Array S w m g ⊕ Fin a)} (y : Walk S r d p)
    (hw : n/2 ≤ 2^w) (hN : total n σ ≤ C*n) :
    Walk n (branchRate D Q P K M w (Fintype.card (RecordWires m g)) B C r) (d+41)
      (A.loan D hb z i j hm hu hh hs hp B p) :=
  let x := Loader.invokeWalk A.order A.src (qualified D Q P w hb z i j)
    (commands (D.Coords Q P) Q (total n σ) hb i j) (filter_pos D Q P K w M) B (hu.trans hw) y
  meter (siteGuards D b Q P K z) (qualified D Q P w hb z i j ∘ packedPairs n σ)
    (recordOrder m g) ⟨0,record_positive g hm⟩ hh hu hs (pins ((donor_count ..).trans hp))
    (x.mono (by omega : S ≤ n) le_rfl le_rfl) hN (by rwa [ZMod.card]) hw

def scheduleRate (D : Seed.BinaryField) (Q q B w m g C r : ℕ) :=
  branchRate D Q (q+1) (innerCount Q) (outerColors B Q) w
    (Fintype.card (RecordWires m g)) B C r

def schedule [NeZero B] (hB : 64 ≤ B) (hp : borrowSize D Q q B w m g S a ≤ h)
    {p : Program (Window.Array S w m g ⊕ Fin a)} (y : Walk S r d p)
    (hw : n/2 ≤ 2^w) (hN : total n σ ≤ C*n)
    (i : Fin (innerCount Q)) (j : ZMod (colorNode B 64 i.val)) :
    Walk n (scheduleRate D Q q B w m g C r) (d+41)
      (A.plan D hB z hm hu hh hs hp p i j) :=
  let hb : colorNode B 64 i.val ≤ outerColors B Q := peak_le (by omega) (by decide) i
  (branch A D z hm hu hh hs hb i j hp B y hw hN).onWires
    (growAt n (RecordWires m g) _ (room D Q (q+1) (innerCount Q) w _ hb))

end CoulombDynamics.Workspace.Borrow.Passes
