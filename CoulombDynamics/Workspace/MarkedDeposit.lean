module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.LabelDeposit
public import CoulombDynamics.Workspace.DepositStream
public import CoulombDynamics.Uniform.Stream.TaggedIndex
public import CoulombDynamics.Uniform.Stream.TaggedBuilt

/-!
# A full table loaded from the zero-record image
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Deposit

open Execution Model Borrow Routing CoulombDynamics.Uniform

variable {D W : Type} [Fintype W] [Fintype D] [Address W] [Address D] {n t : ℕ}

def load_marked (j : D ↪ W) (a : Bits W) (hW : Fintype.card W ≤ n*t) :
    Annotated 1 (loadWalk j a hW).code := by
  let x := Annotated.scanAt (r:=1) (Fintype.card W)
    (fun i => Code.onWires (contact i) (pulse (a i)))
    (fun i => by rw [Code.length_onWires]; exact pulse_length _) le_rfl
    (fun i => (pulse_labelled (a i)).onWires (contact i))
  let y := Annotated.scanAt (r:=3) (Fintype.card D)
    (fun i => Code.onWires (twins i) (swapBits (.inl ()) (.inr ())))
    (fun i => by rw [Code.length_onWires]; exact swapBits_length _ _) le_rfl
    (fun i => (Borrow.swapBits_labelled (.inl ()) (.inr ())).onWires (twins i))
  exact (x.embed .inr).append (y.embed (ports j))

def wrapping_marked (j : D ↪ W) (a : Bits W) (hW : Fintype.card W ≤ n*t)
    {p : Program W} (x : Uniform.Walk n t t p) (m : Marked t x.code) :
    Marked (20*(t+1)) (wrapping j a hW x).code :=
  ((load_marked j a hW).compile.mono (by omega)).surround
    ((m.onWires .inr).mono (by omega))

variable [DecidableEq W] {d m g w : ℕ} {ε G : ℝ}

def marked_table {e : Config n m g ↪ Bits W} {B : Op n m g}
    (x₀ : Config n m g) (hz : records n (recordCode m g) x₀ = 0)
    (j : Data n (RecordWires m g) ↪ W)
    (hin : ∀ x, e x ∘ j = records n (recordCode m g) x)
    (hout : ∀ x, rest j (e x) = rest j (e x₀))
    {p : Program W} (hc : Clean e (fun _ => True) p B ε)
    (hd : RunsIn p d) (hw : Fintype.card W ≤ w)
    (hg : ((p.length+2*(Fintype.card W + 3*(n * Fintype.card (RecordWires m g))) : ℕ):ℝ) ≤ G)
    (hW : Fintype.card W ≤ n*t) (hs : Program.Printable t p) (x : Uniform.Walk n t t p)
    (m₀ : Marked t x.code) :
    MarkedBuilt (fun _ => True) B ε w G (d+8) n (20*(t+1)) := by
  let a := e x₀
  have hu := wrap_clean j a ((hin x₀).trans hz) hin hout hc
  have hl := (load_printable j a).compile.mono (by omega : 1 ≤ 20*(t+1))
  have hs' : Program.Printable (20*(t+1)) (wrap j a p) :=
    (hl.append ((hs.mono (by omega)).onWires .inr)).append hl.inverse
  refine MarkedBuilt.of_program _ hu hw ?_ (wrap_depth _ _ hd) hs' (wrapping j a hW x)
    (wrapping_marked j a hW x m₀)
  apply (Nat.cast_le.mpr (wrap_length j a p)).trans
  simpa only [Data,Fintype.card_prod,Fintype.card_fin] using hg

end CoulombDynamics.Workspace.Deposit
