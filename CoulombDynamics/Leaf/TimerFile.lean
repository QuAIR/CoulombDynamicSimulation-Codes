module

public import CoulombDynamics.Leaf.Page
public import CoulombDynamics.Leaf.DriveImage

/-!
# The four pages of a local evaluator

The transmitted value has a bounded script length followed by
four pages of numerical cells. The decoder returns the same raw
scheme for every assignment of the physical input wires.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Timer

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Leaf.Expr

structure File (D : Type) [Fintype D] (q b : ℕ) where
  steps : ℕ
  short : steps ≤ b
  clock : Page (Fintype.card (Fin q × Pins D q))
  initial : Page (Fintype.card (Pins D q ⊕ Register q))
  updates : Page (Fintype.card (Fin steps × Script.Regs (Pins D q) (Register q) steps))
  output : Page (Fintype.card (Script.Out D))

variable {D : Type} [Fintype D] {q a b t u s : ℕ}

def Snapshot.emit (e : Snapshot D q a b t u s) : File D q b :=
  ⟨e.second.steps,e.second.short,e.first.clock.emit,e.first.initial.emit,
    e.second.updates.emit,e.second.output.emit⟩

def File.decode (z : File D q b) (a t u s : ℕ) : Snapshot D q a b t u s :=
  ⟨⟨Sheet.decode _ _ z.clock,Sheet.decode _ _ z.initial⟩,
   ⟨z.steps,z.short,Sheet.decode _ _ z.updates,Sheet.decode _ _ z.output⟩⟩

@[simp] theorem Snapshot.decode_emit (e : Snapshot D q a b t u s) :
    e.emit.decode a t u s = e := by
  unfold File.decode Snapshot.emit
  simp only [Sheet.decode_emit]

def File.replay [Address D] [DecidableEq D] (z : File D q b) (k a t u s : ℕ) :
    RawScheme D (width q k a b t u s) :=
  (z.decode a t u s).replay k

@[simp] theorem Snapshot.replay_emit [Address D] [DecidableEq D]
    (e : Snapshot D q a b t u s) (k : ℕ) :
    e.emit.replay k a t u s = e.replay k := by
  rw [File.replay,decode_emit]

namespace File

def clk (d q : ℕ) := d+q*q

def startSize (d q : ℕ) := clk d q + Fintype.card (Register q)

def regs (d q b : ℕ) := startSize d q + b*6

@[simp] theorem card_clk (D : Type) [Fintype D] (q : ℕ) :
    Fintype.card (Pins D q) = clk (Fintype.card D) q := by
  simp only [Pins,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,clk]

@[simp] theorem card_start (D : Type) [Fintype D] (q : ℕ) :
    Fintype.card (Pins D q ⊕ Register q) = startSize (Fintype.card D) q := by
  rw [Fintype.card_sum,card_clk]
  rfl

@[simp] theorem card_regs (D : Type) [Fintype D] [Address D] (q j : ℕ) :
    Fintype.card (Script.Regs (Pins D q) (Register q) j) = regs (Fintype.card D) q j := by
  rw [Script.card_regs,card_clk]
  rfl

@[simp] theorem card_out (D : Type) [Fintype D] :
    Fintype.card (Script.Out D) = Fintype.card D+3 := by
  simp [Script.Out]

structure Fits (z : File D q b) (a t u s : ℕ) : Prop where
  clock : z.clock.Fits (clk (Fintype.card D) q) (updateCost q a)
  initial : z.initial.Fits (clk (Fintype.card D) q) (t+1)
  updates : z.updates.Fits (regs (Fintype.card D) q b) (2*b+1)
  output : z.output.Fits (regs (Fintype.card D) q b) (Script.bill b s u+4)

theorem fits_emit [Address D] (e : Snapshot D q a b t u s) : e.emit.Fits a t u s := by
  have h : regs (Fintype.card D) q e.second.steps ≤ regs (Fintype.card D) q b :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ e.second.short) _
  have hl := (card_regs D q e.second.steps).le.trans h
  exact ⟨(Page.fits_emit _).mono (card_clk D q).le le_rfl,
    (Page.fits_emit _).mono (card_clk D q).le le_rfl,
    (Page.fits_emit _).mono hl le_rfl,(Page.fits_emit _).mono hl le_rfl⟩

end File
end CoulombDynamics.Leaf.Timer
