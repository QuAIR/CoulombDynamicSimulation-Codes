module

public import CoulombDynamics.Partition.PlanRates
public import CoulombDynamics.Partition.DispatchBudget
public import CoulombDynamics.Partition.DispatchCall

/-!
# Instantiation of the child invocation with a deterministic dyadic layout
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Workspace Workspace.Network Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 8192

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

open Costs Execution.Overhead

def pads (S R : ℕ) : Pads (Transit.rankBits S R) S R :=
  Transit.packRows S R Fin.val Fin.val_injective Fin.isLt

def call [NeZero S] (N Q P : ℕ) (hs : S ≤ 2^w) (c : Procedure (Array R w m g)) :=
  applyCall m g (plan N Q P w R hs) (pads S R) c

def work : Overhead :=
  let t := RatesPoly.transfer (Overhead.input+1) Overhead.input RatesPoly.record
  let l := (2*planFee+Costs.output+1)+8*t+8*t
  Costs.output+RatesPoly.record+(2*l+(tags+1))

theorem rank_limit {H : ℕ} (hs : S ≤ 2^w) (hr : R ≤ S) (hw : w ≤ H) :
    Transit.rankBits S R ≤ (input+1 : Overhead) H := by
  apply Transit.rankBits_le
  change S+R ≤ 2^(H+1)
  rw [pow_succ]
  have := hs.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  omega

theorem pad_limit (hs : 0 < S) (hr : R ≤ S) :
    2^(Transit.rankBits S R+1) ≤ 8*S := by
  exact (Transit.pad_le (show 0 < S+R by omega)).trans (by omega)

theorem parcel_bits {H : ℕ} (hw : w ≤ H) (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Fintype.card (Parcel w m g) ≤ RatesPoly.record H :=
  (Fintype.card_le_of_embedding parcel).trans (Transit.row_le hw hm hg)

theorem header_bits {H : ℕ} (hw : w ≤ H) (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Fintype.card (Header w) ≤ RatesPoly.record H :=
  (Fintype.card_le_of_embedding (Function.Embedding.inl : Header w ↪ Row w m g)).trans
    (Transit.row_le hw hm hg)

variable [NeZero S] {H a v : ℕ} {c : Procedure (Array R w m g)}

theorem call_fits (e : Room N Q P w H) (hs : S ≤ 2^w) (hr : R ≤ S)
    (hm : m ≤ 2^H) (hg : g ≤ 2^H) (hc : c.Fits v a) :
    (call N Q P hs c).Fits (S*work H+v) (work H+a) := by
  have hk := rank_limit hs hr e.storage
  have hw : w ≤ Overhead.input H := e.storage
  exact applyCall_fits (pads S R) (e.schedule R hs e.storage).rate hr e.out
    (pad_limit (NeZero.pos S) hr)
    (RatesPoly.transfer_bound hk hw (header_bits e.storage hm hg))
    (RatesPoly.transfer_bound hk hw (parcel_bits e.storage hm hg))
    (Transit.row_le e.storage hm hg) (Nat.succ_le_succ e.label) hc

theorem call_idle (N Q P : ℕ) (hs : S ≤ 2^w) (hr : R < 2^w) (hc : c.Idle) :
    (call N Q P hs c).Idle :=
  applyCall_idle (pads S R) hr (plan_zero N Q P w R hs) hc

variable [NeZero Q] [Fintype J] {A : Layout N S J V} {D : System n m g N w σ V}
  {ξ T ε : ℝ} {W : ℕ}

theorem call_acts (h : Widths N Q w) (hs : S < 2^w) (hr : R < 2^w)
    (hξ : 0 ≤ ξ) (ha : A.Valid D Q P W ξ T) (hc : ChildActs h.four hξ ha c ε) :
    (call N Q P hs.le c).Acts (A.prepared D Q P) ((A.batch D Q P T).invoke R) ε :=
  applyCall_acts h.four hξ ha (pads S R) hr (fun z => plan_run hs.le A D z h hs hr) hc

end CoulombDynamics.Partition.Window.Dispatch
