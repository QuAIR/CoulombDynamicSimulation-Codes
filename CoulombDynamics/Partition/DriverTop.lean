module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.DriverBounds
public import CoulombDynamics.Partition.TreeStream

/-!
# Final linear reservation and depth for a bank of physical slots
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution ColorWord Schedule Dispatch.Costs CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 640000

variable {n N Q P S w H m g d warm W : ℕ} {leaf : Overhead} {J σ V : Type}

def budget (leaf : Overhead) : Overhead :=
  slotOverhead * rate leaf + (Overhead.input+1)*rate leaf + rate leaf + stepError 1

def bank (C : Driver leaf N Q P H m g w) (hS : 0 < S) (hs : S ≤ 2*N) :=
  C.build (treeDepth Q N) 3 S hS hs

abbrev layout (Q N S : ℕ) := Schedule.build Q (treeDepth Q N) 3 S

def top (C : Driver leaf N Q P H m g w) (hS : 0 < S) (hs : S ≤ 2*N) :
    C.Bounds S (treeDepth Q N) (layout Q N S) (C.bank hS hs) :=
  C.bounds _ _ _ hS hs

variable (C : Driver leaf N Q P H m g w) (hS : 0 < S) (hs : S ≤ 2*N)

theorem top_volume (C : Driver leaf N Q P H m g w) (S : ℕ) :
    (layout Q N S).volume * rate leaf H ≤ S * budget leaf H := by
  have hq : 2 ≤ Q := by have := C.room.four; omega
  have hv := Schedule.volume_linear (S := S) hq (treeDepth_le C.order_pos C.room.log)
    (show 3 ≤ 3 from le_rfl)
  have h₁ : slotOverhead Q ≤ slotOverhead H := slotOverhead.monotone C.room.Qle
  refine (Nat.mul_le_mul_right _ (hv.trans (Nat.mul_le_mul_left _ h₁))).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

theorem top_stack (C : Driver leaf N Q P H m g w) :
    (treeDepth Q N+1) * rate leaf H ≤ budget leaf H := by
  have hd := (treeDepth_le C.order_pos C.room.log).trans C.room.Qle
  have h₁ := Nat.mul_le_mul_right (rate leaf H) (Nat.succ_le_succ hd)
  exact h₁.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

theorem top_depth (_C : Driver leaf N Q P H m g w) (S : ℕ) :
    (layout Q N S).visits * rate leaf H ≤ 3^(treeDepth Q N+1) * budget leaf H := by
  have ht := Schedule.visits_le Q (treeDepth Q N) 3 S
  exact Nat.mul_le_mul (show (layout Q N S).visits ≤ _ by unfold layout; omega)
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

def reserve {X : Type} [Fintype X] [Address X] {a : ℕ} (h : Fintype.card X ≤ a) : X ↪ Fin a where
  toFun u := Fin.castLE h (Address.number X u)
  inj' _ _ he := (Address.number X).injective (Fin.ext (congrArg (@Fin.val a) he))

def scratch : (C.bank hS hs).Aux ↪ Extra (budget leaf) H S :=
  reserve ((C.top hS hs).fits.memory.trans (C.top_volume S))

def program : Program (Registers (budget leaf) H S w m g) :=
  Program.onWires (Procedure.wires (C.scratch hS hs)) (C.bank hS hs).program

theorem program_length : (C.program hS hs).length ≤ S * budget leaf H := by
  rw [program,Program.length_onWires]
  exact (C.top hS hs).fits.length.trans (C.top_volume S)

theorem mapped_depth {X Y : Type} [DecidableEq X] [DecidableEq Y] {p : Procedure X} {v a b : ℕ}
    (hp : p.Fits v a) (j : p.Aux ↪ Y) (ha : a ≤ b) :
    RunsIn (Program.onWires (Procedure.wires j) p.program) b :=
  (hp.depth.weaken ha).map _

theorem program_depth : RunsIn (C.program hS hs) (3^(treeDepth Q N+1) * budget leaf H) :=
  Instances.runs (mapped_depth (C.top hS hs).fits (C.scratch hS hs) (C.top_depth S))

theorem program_idle : Sends (C.program hS hs) 0 0 :=
  Instances.sends ((C.top hS hs).idle.onWires (C.scratch hS hs))

theorem program_sourced (h : Program.Sourced C.table) : Program.Sourced (C.program hS hs) :=
  Program.Sourced.onWires ((C.top hS hs).source h) _

def program_walk : Walk S (budget leaf H) (budget leaf H) (C.program hS hs) :=
  ((C.top hS hs).trace.asWalk C.top_stack
    ((C.top_volume S).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))).onWires
      (Procedure.wires (C.scratch hS hs))

end CoulombDynamics.Partition.Window.Driver
