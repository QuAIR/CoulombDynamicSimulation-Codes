module

public import CoulombDynamics.Leaf.TimerFile

/-!
# Bit counts for serialized path evaluators

The script length is sent in a fixed field. All register indices
and literal magnitudes are included in the cost of the four pages.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Timer.File

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution
open CoulombDynamics.Leaf.Expr

variable {D : Type} [Fintype D] [Address D] {q a b t u s : ℕ}

def space (z : File D q b) (a t u s : ℕ) :=
  let d := Fintype.card D
  let i := clk d q
  let j := regs d q b
  b + z.clock.space i (updateCost q a) + z.initial.space i (t+1) +
    z.updates.space j (2*b+1) + z.output.space j (Script.bill b s u+4)

def spaceBound (d q a b t u s : ℕ) :=
  let i := clk d q
  let j := regs d q b
  b + Page.spaceBound i (q*i) (updateCost q a) + Page.spaceBound i (startSize d q) (t+1) +
    Page.spaceBound j (b*j) (2*b+1) + Page.spaceBound j (d+3) (Script.bill b s u+4)

theorem slots (z : File D q b) :
    Fintype.card (Fin z.steps × Script.Regs (Pins D q) (Register q) z.steps) ≤
      b * regs (Fintype.card D) q b := by
  rw [Fintype.card_prod,Fintype.card_fin,card_regs]
  exact Nat.mul_le_mul z.short (Nat.add_le_add_left (Nat.mul_le_mul_right _ z.short) _)

theorem space_le {z : File D q b} (h : z.Fits a t u s) :
    z.space a t u s ≤ spaceBound (Fintype.card D) q a b t u s := by
  unfold space spaceBound
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    ((Page.space_le h.clock).trans (Page.space_mono le_rfl (by
      rw [Fintype.card_prod,Fintype.card_fin,card_clk]) le_rfl)))
    ((Page.space_le h.initial).trans (Page.space_mono le_rfl (card_start D q).le le_rfl)))
    ((Page.space_le h.updates).trans (Page.space_mono le_rfl z.slots le_rfl)))
    ((Page.space_le h.output).trans (Page.space_mono le_rfl (card_out D).le le_rfl))

theorem emit_space (e : Snapshot D q a b t u s) :
    e.emit.steps < 2^b ∧ e.emit.space a t u s ≤ spaceBound (Fintype.card D) q a b t u s :=
  ⟨e.emit.short.trans_lt Nat.lt_two_pow_self,space_le (fits_emit e)⟩

end CoulombDynamics.Leaf.Timer.File
