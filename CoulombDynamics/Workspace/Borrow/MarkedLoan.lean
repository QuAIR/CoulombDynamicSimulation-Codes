module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.MarkedMeter

/-!
# A color lookup encloses one numerical child port
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Passes

open Execution CoulombDynamics.Uniform CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 650000

variable {n S m g a h Q P K M b q B w C r d c : ℕ} {σ : Type} [Fintype σ] [Address σ]

variable [NeZero S] (A : Payload n m g w σ) (D : Seed.BinaryField)
  (z : Packed n σ → D.carrier) (hm : 1 ≤ m) (hu : S ≤ n/2)
  (hh : h ≤ n/2) (hs : h+S ≤ n/2)

def widenMarked {W : Type} {r d s n : ℕ} {p : Program W}
    (x : Walk s r d p) (h : s ≤ n) (y : Marked c x.code) :
    Marked c (x.mono h le_rfl le_rfl).code := y

def branchMarked [NeZero b] (hb : b ≤ M) (i : Fin K) (j : ZMod b)
    (hp : bitBudget D Q P K M w (Fintype.card (RecordWires m g)) S a ≤ h) (B : ℕ)
    {p : Program (Window.Array S w m g ⊕ Fin a)} (y : Walk S r d p)
    (hw : n/2 ≤ 2^w) (hN : total n σ ≤ C*n) (hc : 3 ≤ c) :
    Marked c y.code → Marked c (branch A D z hm hu hh hs hb i j hp B y hw hN).code :=
  fun supplier =>
  let x := Loader.invokeWalk A.order A.src (qualified D Q P w hb z i j)
    (commands (D.Coords Q P) Q (total n σ) hb i j) (filter_pos D Q P K w M) B (hu.trans hw) y
  let port := Loader.invokeMarked A.order A.src (qualified D Q P w hb z i j)
    (commands (D.Coords Q P) Q (total n σ) hb i j) (filter_pos D Q P K w M) B (hu.trans hw) y (by omega) supplier
  have hsn : S ≤ n := by omega
  meterMarked (M:=M) (siteGuards D b Q P K z) (qualified D Q P w hb z i j ∘ packedPairs n σ)
    (recordOrder m g) ⟨0,record_positive g hm⟩ hh hu hs (pins ((donor_count ..).trans hp))
    (x.mono hsn le_rfl le_rfl) hN (by rwa [ZMod.card]) hw hc (widenMarked x hsn port)

def scheduleMarked [NeZero B] (hB : 64 ≤ B) (hp : borrowSize D Q q B w m g S a ≤ h)
    {p : Program (Window.Array S w m g ⊕ Fin a)} (y : Walk S r d p)
    (hw : n/2 ≤ 2^w) (hN : total n σ ≤ C*n)
    (hc : 3 ≤ c) (i : Fin (innerCount Q)) (j : ZMod (colorNode B 64 i.val)) :
    Marked c y.code → Marked c (schedule A D z hm hu hh hs hB hp y hw hN i j).code :=
  fun supplier =>
  let hb : colorNode B 64 i.val ≤ outerColors B Q := peak_le (by omega) (by decide) i
  (branchMarked A D z hm hu hh hs hb i j hp B y hw hN hc supplier).onWires
    (growAt n (RecordWires m g) _ (room D Q (q+1) (innerCount Q) w _ hb))

end CoulombDynamics.Workspace.Borrow.Passes
