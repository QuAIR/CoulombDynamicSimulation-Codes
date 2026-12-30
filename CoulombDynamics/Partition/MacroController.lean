module

public import CoulombDynamics.Partition.MacroCharge
public import CoulombDynamics.Partition.AddressedSolver

/-!
# The finite numerical driver and its actual output

Only an accumulator supplied by the consumer is retained between gate
visits, in addition to the packed cursor. The accounting list below is
a proof device and is not passed to any instruction of the printer.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition

open Execution Macro CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

namespace Macro

open Stream.Cursor

theorem pump_succ {α β : Type} (next : ℕ → Dispatch α) (consume : β → α → β)
    (j k : ℕ) (b : β) :
    pump next consume (j+1) k b =
      let x := pump next consume j k b
      if x.2 = 0 then (x.1,0)
      else (push consume x.1 (next x.2).out,(next x.2).bank) := by
  induction j generalizing k b with
  | zero => simp [pump]; rfl
  | succ j ih =>
    rw [pump]
    conv_rhs => rw [pump]
    split
    · simp
    exact ih _ _

end Macro

namespace Window.Driver

variable {N Q P S w H m g : ℕ} {leaf : Overhead} {β : Type}
  (C : Driver leaf N Q P H m g w) (u : Overhead)

def runPacked (S : ℕ) (consume : β → Gate (Registers u H S w m g) → β) (j : ℕ) (b : β) :=
  Macro.pump (C.readPacked u S) consume j 1 b

theorem packed_eq (h : Addressed leaf u) (hv : budget leaf H ≤ u H)
    (hS : 0 < S) (hs : S ≤ 2*N)
    (consume : β → Gate (Registers u H S w m g) → β) (j : ℕ) (b : β) :
    C.runPacked u S consume j b = C.run u S consume j b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hk := (h.controller C hS hs consume b).2.2.1 j
    have hi := (C.readPacked_eq u hS hs hv hk).1
    unfold runPacked run at *
    rw [pump_succ,pump_succ,ih]
    simp only [hi]

theorem cursor_trace (S j k : ℕ) (consume : β → Gate (Registers u H S w m g) → β) (b : β) :
    (Macro.pump (C.issue u S) consume j k b).1 =
      (C.counters u S j k).foldl
        (fun a z => Stream.Cursor.push consume a (C.issue u S z).out) b := by
  induction j generalizing b k with
  | zero => rfl
  | succ j ih =>
    simp only [pump,counters]
    split
    · rfl
    rw [List.foldl_cons]
    exact ih _ _

theorem printer (h : Addressed leaf u) (hv : budget leaf H ≤ u H)
    (hS : 0 < S) (hs : S ≤ 2*N)
    (consume : β → Gate (Registers u H S w m g) → β) (b : β) :
    C.runPacked u S consume (Walk.fuel S (u H)) b = ((C.resolve u S).foldl consume b,0) ∧
    (∀ j, (C.runPacked u S consume j b).2 < 2^(pcBits u H)) ∧
    (∀ k < 2^Walk.cursorBits S (u H) (u H),
      (C.compressedStack u S k).length * (6*wordBits u H+1) ≤ stackBits u H ∧
      C.accessCharge u S k ≤ accessRate leaf u H) ∧
    C.totalCharge u S ≤ (S+1)*totalRate leaf u H := by
  have hx := h.controller C hS hs consume b
  simp only [C.packed_eq u h hv hS hs]
  exact ⟨hx.1,fun j => (hx.2.2.1 j).trans_le (Nat.pow_le_pow_right (by decide) (C.pc_bound u hs)),
    fun k hk => ⟨(C.readPacked_eq u hS hs hv hk).2,C.access_le u h hv hS hs k⟩,
    C.total_le u h hv hS hs⟩

theorem print_tree (hS : 0 < S) (hs : S ≤ 2*N)
    (consume : β → Gate (Registers (printBudget leaf) H S w m g) → β) (b : β) :
    C.runPacked (printBudget leaf) S consume (Walk.fuel S (printBudget leaf H)) b =
      ((C.resolve (printBudget leaf) S).foldl consume b,0) :=
  (C.printer _ (addressed leaf) (budget_le_printBudget leaf H) hS hs consume b).1

end Window.Driver
end CoulombDynamics.Partition
