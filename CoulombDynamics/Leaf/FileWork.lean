module

public import CoulombDynamics.Leaf.FileSpace

/-!
# Visits and stack transfers during evaluator replay

The machine may request a fresh input image for each output bit
of each register. This count allows that repetition. It includes a
linear search through the rows at each table lookup.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Leaf.Expr

namespace Expr

theorem Sheet.work_mono {n m n' m' : ℕ} (k w t : ℕ) (hn : n ≤ n') (hm : m ≤ m') :
    Sheet.workBound n m k w t ≤ Sheet.workBound n' m' k w t := by
  unfold Sheet.workBound
  gcongr

theorem Image.work_mono {n j n' j' : ℕ} (k w : ℕ) (hn : n ≤ n') (hj : j ≤ j') :
    Image.workBound n j k w ≤ Image.workBound n' j' k w :=
  Nat.mul_le_mul_left _ (Sheet.work_mono _ _ _ hn (Nat.mul_le_mul hj hn))

end Expr

namespace Timer.File
set_option synthInstance.maxSize 2048
variable {D : Type} [Fintype D] [Address D] [DecidableEq D] {q a b t u s : ℕ}

def repetitions (d q b w : ℕ) := regs d q b * (1+w)

def charge (d q b w clock init step result : ℕ) :=
  (d+3)*(repetitions d q b w*(clock+init)+step)+result

theorem charge_mono (d q b w : ℕ) {c i p r c' i' p' r' : ℕ}
    (hc : c ≤ c') (hi : i ≤ i') (hp : p ≤ p') (hr : r ≤ r') :
    charge d q b w c i p r ≤ charge d q b w c' i' p' r' := by
  unfold charge
  gcongr

def visits (e : Snapshot D q a b t u s) (w : ℕ) :=
  let v := selectField (I:=Pins D q) w
  let z := selectField (I:=Script.Regs (Pins D q) (Register q) e.second.steps) w
  charge (Fintype.card D) q b w (Image.work w e.first.clock) (Sheet.work v e.first.initial)
    (Image.work w e.second.updates) (Sheet.work z e.second.output)

def visitsBound (d q a b t u s w : ℕ) :=
  let i := clk d q
  let j := regs d q b
  charge d q b w (Image.workBound i q (updateCost q a) w)
    (Sheet.workBound i (startSize d q) (t+1) w (1+w))
    (Image.workBound j b (2*b+1) w)
    (Sheet.workBound j (d+3) (Script.bill b s u+4) w (1+w))

theorem visits_le (e : Snapshot D q a b t u s) (w : ℕ) :
    visits e w ≤ visitsBound (Fintype.card D) q a b t u s w := by
  have h : Fintype.card (Script.Regs (Pins D q) (Register q) e.second.steps) ≤
      regs (Fintype.card D) q b := by
    rw [card_regs]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ e.second.short) _
  have sel {I : Type} [Fintype I] [DecidableEq I] (i : I) :
      (selectField w i).size ≤ 1+w := by simp [selectField,Arithmetic.Z,Signed]
  exact charge_mono _ _ _ _
    ((Image.work_le w e.first.clock).trans (Image.work_mono _ _ (card_clk D q).le le_rfl))
    ((Sheet.work_le (selectField w) sel e.first.initial).trans
      (Sheet.work_mono _ _ _ (card_clk D q).le (card_start D q).le))
    ((Image.work_le w e.second.updates).trans (Image.work_mono _ _ h e.second.short))
    ((Sheet.work_le (selectField w) sel e.second.output).trans
      (Sheet.work_mono _ _ _ h (card_out D).le))

def expense (d q k a b t u s : ℕ) :=
  spaceBound d q a b t u s + visitsBound d q a b t u s (width q k a b t u s) +
    budget d q k a b t u s

theorem expense_le (e : Snapshot D q a b t u s) (k : ℕ) (mask : D → Bool)
    (h : ((e.replay k).protect.check s mask).budget ≤ budget (Fintype.card D) q k a b t u s) :
    e.emit.space a t u s + visits (e.emit.decode a t u s) (width q k a b t u s) +
      ((e.emit.replay k a t u s).protect.check s mask).budget ≤
        expense (Fintype.card D) q k a b t u s := by
  rw [Snapshot.decode_emit,Snapshot.replay_emit]
  exact Nat.add_le_add (Nat.add_le_add (emit_space e).2 (visits_le _ _)) h

end Timer.File
end CoulombDynamics.Leaf
