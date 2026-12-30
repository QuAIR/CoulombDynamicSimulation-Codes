module

public import CoulombDynamics.Partition.DispatchDevices
public import CoulombDynamics.Partition.Padding

/-!
# Explicit charges of a routed recursive invocation
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Execution ColorWord Workspace Workspace.Routing
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 640000

variable {N Q P S R w m g k a v d : ℕ} {p : Plan N Q P S w} (e : Pads k S R)
  {c : Procedure (Array R w m g)}

theorem applyCall_idle (hr : R < 2^w) (hp : p.run 0 = 0) (hc : c.Idle) :
    (applyCall m g p e c).Idle := by
  have h₁ : (write (R := R) m g p).Idle := Procedure.readInto_idle _ _ hp
  have h₂ : (forms m g e N Q P w).Idle :=
    Transit.moveStage_idle _ _ _ Fin.val_injective (fun t => (Nat.succ_le_of_lt t.isLt).trans_lt hr)
  have h₃ : (parcels m g e N Q P w).Idle :=
    Transit.moveStage_idle _ _ _ Fin.val_injective (fun t => (Nat.succ_le_of_lt t.isLt).trans_lt hr)
  have hs : Sends (signList N Q P S R w m g) 0 0 :=
    Sends.onWires phasePort (phases_idle _ _) rfl
  have hk := (hc.place childPort).serial (Procedure.quick_idle hs)
  have ht := ((h₁.serial h₂).serial h₃).bracket hk
  exact Procedure.Idle.changeEq (Procedure.Idle.allocate ht.changeEq)

def loadCost (a b t : ℕ) := (2*a+b+1)+8*t+8*t

def fee (a b t l z : ℕ) := b+l+(2*loadCost a b t+z)

theorem load_fits (m g : ℕ) {b t : ℕ} (hp : Rate p S a)
    (hb : Fintype.card (Output Q w) ≤ b) (hn : 2^(k+1) ≤ 8*S)
    (hf : Transit.cost k w (Fintype.card (Header w)) ≤ t)
    (hu : Transit.cost k w (Fintype.card (Parcel w m g)) ≤ t) :
    (load m g p e).Fits (S*loadCost a b t) (loadCost a b t) := by
  have h₀ : Fintype.card (Fin S × Output Q w) ≤ S*b := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ hb
  have h₁ : (write (R := R) m g p).Fits (S*(2*a+b+1)) (2*a+b+1) :=
    (Procedure.readInto_fits _ _ hp h₀).weaken (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have hh {r : ℕ} (hr : r ≤ t) : 2^(k+1)*r ≤ S*(8*t) :=
    (Nat.mul_le_mul hn hr).trans_eq (by ring)
  have h₂ : (forms m g e N Q P w).Fits (S*(8*t)) (8*t) :=
    (Transit.moveStage_fits _ _ _).weaken (hh hf) (by omega)
  have h₃ : (parcels m g e N Q P w).Fits (S*(8*t)) (8*t) :=
    (Transit.moveStage_fits _ _ _).weaken (hh hu) (by omega)
  exact ((h₁.serial h₂).serial h₃).weaken (by unfold loadCost; ring_nf; exact le_rfl) le_rfl

theorem applyCall_fits {b t l z : ℕ} (hp : Rate p S a) (hr : R ≤ S)
    (hb : Fintype.card (Output Q w) ≤ b) (hn : 2^(k+1) ≤ 8*S)
    (hf : Transit.cost k w (Fintype.card (Header w)) ≤ t)
    (hu : Transit.cost k w (Fintype.card (Parcel w m g)) ≤ t)
    (hl : Fintype.card (Row w m g) ≤ l) (hz : innerCount Q+1 ≤ z) (hc : c.Fits v d) :
    (applyCall m g p e c).Fits (S*fee a b t l z + v) (fee a b t l z + d) := by
  have hs : RunsIn (signList N Q P S R w m g) z :=
    ((phases_depth S (innerCount Q)).map phasePort).weaken hz
  have hl' : (signList N Q P S R w m g).length ≤ S*z := by
    rw [signList,Program.length_onWires]
    exact (phases_length _ _).trans (Nat.mul_le_mul_left _ hz)
  have hk := (hc.place childPort).serial (Procedure.quick_fits hs hl')
  have ht := (load_fits e m g hp hb hn hf hu).bracket hk
  have hw : Fintype.card (Work Q S R w m g) ≤ S*(b+l) := by
    unfold Work Array
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (α := Fin R),
      Fintype.card_fin, Fintype.card_fin, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left S hb) (Nat.mul_le_mul hr hl)
  apply Procedure.Fits.changeEq (i := inferInstanceAs (DecidableEq (Register N Q P S w m g)))
  refine (Procedure.Fits.allocate ht.changeEq).changeEq.weaken ?_ ?_
  · unfold fee
    rw [Nat.mul_add S (b+l),Nat.mul_add S (2*_),Nat.mul_left_comm S 2]
    omega
  unfold fee
  omega

end CoulombDynamics.Partition.Window.Dispatch
