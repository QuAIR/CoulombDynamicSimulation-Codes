module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.MarkedBank
public import CoulombDynamics.Partition.RowEquality

/-!
# Source readers for coherent routing and the bottom solver

Structured scans retain their own walk. At a permutation the loader is
fed the bit computed from the row address. Only the short program for
one selected leaf is read as a list.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition

open Workspace Workspace.Routing Execution CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

namespace Visit

variable {I O D X Y : Type} {n s t b : ℕ}

def markInto [Fintype I] [Address I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]
    {p : Network I O} (x : Pace n s p) (f : (I ⊕ O) ↪ D)
    (hc : Fintype.card O ≤ n*b) (hn : 0 < n) :
    Marked 1 (readInto x f hc hn).code :=
  (x.clean_tags hc).compile.onWires (Procedure.probe f)

def markPair {u : Stream (Gate (D ⊕ X))} {v : Stream (Gate (D ⊕ Y))}
    (x : Marked t u) (y : Marked t v) :
    Marked t (W := D ⊕ X ⊕ Y)
      ((u.map (Gate.map (Procedure.wires Function.Embedding.inl))).append
        (v.map (Gate.map (Procedure.wires Function.Embedding.inr)))) :=
  (x.onWires (Procedure.wires Function.Embedding.inl)).append
    (y.onWires (Procedure.wires Function.Embedding.inr))

end Visit

namespace Transit

variable {S T I D : Type} {w k n a z : ℕ} [Fintype S] [Address S] [Fintype T] [Address T] [Fintype I] [Address I]
  [DecidableEq I] (e : (S ⊕ T) ↪ Index (k+1)) (f : T → ℕ)

def markMove (j : Ports S T I w ↪ D)
    (u : Bits (Exchange.Wires k w I)) (hu : literal e f w I = u)
    (hr : deviceRate k w (Fintype.card I) ≤ a) (hp : 2^(k+1) ≤ n*z) (hn : 0 < n) :
    Marked 2 (moveBits e f j u hu hr hp hn).code :=
  (cursorArithmetic e f I w u hu).compile.onWires
    (Function.Embedding.sumMap j (Function.Embedding.refl _))

end Transit

namespace Window

open ColorWord ControlWord Natural Parallel Dispatch.Costs

variable {N Q P S R w m g H z : ℕ}

def markHeads (a : Room N Q P w H) (S m g : ℕ) (hS : 0 < S) :
    Marked 1 (openVisit a S m g hS).code := by
  have hc : Fintype.card (Fin S × Unit) ≤ S*1 := by simp [Fintype.card_prod]
  let x := Pace.rows S (Read.root w Q) a.root_price
  let y := Visit.markInto x
    (Head.ports (N:=N) (Q:=Q) (P:=P) (S:=S) (w:=w) (m:=m) (g:=g)) hc hS
  unfold openVisit
  exact y

namespace Dispatch

open Costs

def markLoad [NeZero S] (a : Room N Q P w H) (hs : S ≤ 2^w) (hr : R ≤ S)
    (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Marked 2 (loadVisit a hs hr hm hg).code := by
  have hS := NeZero.pos S
  have hk := rank_limit hs hr a.storage
  have hw : w ≤ Overhead.input H := a.storage
  have hp : 2^(Transit.rankBits S R+1) ≤ S*8 := (pad_limit hS hr).trans_eq (Nat.mul_comm ..)
  have hb : Fintype.card (Fin S × Output Q w) ≤ S*Costs.output H := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ a.out
  let x := Visit.markInto (a.schedule R hs a.storage) (reader (R := R) (m := m) (g := g)) hb hS
  let y := Transit.markMove (pads S R) Fin.val
    (formPort (N := N) (P := P) (Q := Q) (m := m) (g := g))
    (Transit.packedBits S R w _) (Transit.dispatch_literal S R w _)
    (RatesPoly.device_bound hk hw (header_bits a.storage hm hg)) hp hS
  let z := Transit.markMove (pads S R) Fin.val
    (parcelPort (N := N) (P := P) (Q := Q) (m := m) (g := g))
    (Transit.packedBits S R w _) (Transit.dispatch_literal S R w _)
    (RatesPoly.device_bound hk hw (parcel_bits a.storage hm hg)) hp hS
  let xy := Visit.markPair (x.mono (by decide : 1 ≤ 2)) y
  let xyz := Visit.markPair xy z
  exact xyz

end Dispatch

namespace LeafTransfer

open Execution.Overhead

variable {M : Type} {q : Program (LeafBus Q w m g ⊕ M)}

def markTransfer (a : Room N Q P w H) (M : Type)
    (hs : S < 2^w) (hS : 0 < S) (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Annotated 2 (transferWalk a M hs hS hm hg).code := by
  have hw : 2*w ≤ (2*Overhead.input : Overhead) H := Nat.mul_le_mul_left _ a.storage
  have hc : Fintype.card (Routing.Block S (Fin (2*w))) ≤ S*(2*Overhead.input : Overhead) H := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ hw
  let x := (keyPace a S).clean_tags hc
  let y := Transit.cursorArithmetic (plan S Q) flat (Row w m g) (2*w)
    (Transit.packedBits S (S * leafWidth Q) (2*w) _) (Transit.leaf_literal S Q (2*w) _)
  let left := (x.mono (by decide : 1 ≤ 2)).embed
    (probe (Q:=Q) (S:=S) (w:=w) (k:=levels S Q) (m:=m) (g:=g) (M:=M))
  let right := y.embed (channel (Q:=Q) (S:=S) (w:=w) (k:=levels S Q) (m:=m) (g:=g) (M:=M))
  exact left.append right

def markLeaves [Fintype M] [Address M] [DecidableEq M] (a : Room N Q P w H) (leaf : Overhead)
    (hq : q.length ≤ leaf H) (hs : S < 2^w) (hS : 0 < S) (hm : m ≤ 2^H) (hg : g ≤ 2^H)
    (hz : 2 ≤ z) (l : Program.Labelled z q) :
    Marked z (visit a leaf hq hs hS hm hg).code := by
  let x := (markTransfer a M hs hS hm hg).compile
  let y := Bank.markPass (applyAt (levels S Q) S q)
    (fun i => (Program.length_onWires _ _).le.trans hq)
    (fun i => l.onWires (localBank i))
  exact (x.mono hz).surround y

end LeafTransfer
end Window
end CoulombDynamics.Partition
