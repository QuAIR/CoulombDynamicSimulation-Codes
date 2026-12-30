module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Deposited
public import CoulombDynamics.Workspace.Borrow.PrintBits
public import CoulombDynamics.Uniform.Stream.Pass
public import CoulombDynamics.Execution.Scheduled

/-!
# Loading and restoring a full table in a single streamed traversal
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Deposit

open Execution Model Borrow Routing

variable {D W : Type} [Fintype W] [Address W] [Fintype D] [Address D] {n t : ℕ}

theorem pulse_printable (b : Bit) : Code.Printable 1 (pulse b) := by
  unfold pulse
  split
  · exact .nil
  exact .cons (.flip _) .nil

theorem load_printable (j : D ↪ W) (a : Bits W) : Code.Printable 1 (load j a) :=
  ((across_printable _ _ (fun _ => pulse_printable _)).onWires _).append
    ((swapRows_printable _).onWires _)

def loadWalk (j : D ↪ W) (a : Bits W) (hW : Fintype.card W ≤ n*t) :
    Uniform.Walk n ((t+1)*3+(t+1)*5+1) 2 (load j a) := by
  have hD := (Fintype.card_le_of_embedding j).trans hW
  rw [Nat.mul_comm n t] at hD hW
  let x := Uniform.Walk.scan (r:=1) (Fintype.card W)
    (fun i => Code.onWires (contact i) (pulse (a i)))
    (fun i => by rw [Code.length_onWires]; exact pulse_length _) le_rfl
  let y := Uniform.Walk.scan (r:=3) (Fintype.card D)
    (fun i => Code.onWires (twins i) (swapBits (.inl ()) (.inr ())))
    (fun i => by rw [Code.length_onWires]; exact swapBits_length _ _) le_rfl
  exact ((x.scale hW).embed .inr).append ((y.scale hD).embed (ports j))

def wrapping (j : D ↪ W) (a : Bits W) (hW : Fintype.card W ≤ n*t) {p : Program W}
    (x : Uniform.Walk n t t p) : Uniform.Walk n (20*(t+1)) (20*(t+1)) (wrap j a p) :=
  ((loadWalk j a hW).compile.surround (x.onWires .inr)).mono le_rfl (by omega) (by omega)

variable [DecidableEq W] {d m g w : ℕ} {ε G : ℝ}

theorem stream_table {e : Config n m g ↪ Bits W} {B : Op n m g}
    (x₀ : Config n m g) (j : Data n (RecordWires m g) ↪ W)
    (hin : ∀ x, e x ∘ j = records n (recordCode m g) x)
    (hout : ∀ x, rest j (e x) = rest j (e x₀))
    {p : Program W} (hc : Clean e (fun _ => True) p B ε)
    (hd : RunsIn p d) (hw : Fintype.card W ≤ w)
    (hg : ((p.length+2*(Fintype.card W + 3*(n * Fintype.card (RecordWires m g))) : ℕ):ℝ) ≤ G)
    (hW : Fintype.card W ≤ n*t) (hs : Program.Printable t p) (x : Uniform.Walk n t t p) :
    Scheduled (fun _ => True) B ε w G (d+8) n (20*(t+1)) := by
  let a := overwrite j 0 (e x₀)
  have hu := wrap_clean j a (overwrite_comp _ _ _) hin
    (fun x => (hout x).trans (rest_overwrite j 0 (e x₀)).symm) hc
  have hl := (load_printable j a).compile.mono (by omega : 1 ≤ 20*(t+1))
  have hs' : Program.Printable (20*(t+1)) (wrap j a p) :=
    (hl.append ((hs.mono (by omega)).onWires .inr)).append hl.inverse
  refine Scheduled.of_program _ hu hw ?_ (wrap_depth _ _ hd) hs' (wrapping j a hW x)
  apply (Nat.cast_le.mpr (wrap_length j a p)).trans
  simpa only [Data,Fintype.card_prod,Fintype.card_fin] using hg

end CoulombDynamics.Workspace.Deposit
