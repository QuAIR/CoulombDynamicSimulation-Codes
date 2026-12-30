module

public import CoulombDynamics.Partition.Schedule
public import CoulombDynamics.Execution.Composition
import Mathlib.Tactic.Linarith

/-!
# Compiling the fixed tree to logical gates

All lists use the same ambient wires. A surrounding block computes its child's
enable bit in the routing segment. The child need not acquire an additional
control for every ancestor. Each program carries a schedule for that very list.
-/

@[expose] public section

namespace CoulombDynamics.Partition

open Execution
open scoped Matrix

variable {W : Type} [DecidableEq W]

/-- A flattened list with a certified parallel schedule. -/
structure Timed (W : Type) [DecidableEq W] where
  gates : Program W
  depth : ℕ
  runs : RunsIn gates depth

namespace Timed

def idle : Timed W := ⟨[], 0, .empty⟩

def serial (p q : Timed W) : Timed W :=
  ⟨p.gates ++ q.gates, p.depth + q.depth, p.runs.serial q.runs⟩

def reverse (p : Timed W) : Timed W :=
  ⟨Program.inverse p.gates, p.depth, p.runs.inverse⟩

def sequential (p : Program W) : Timed W := ⟨p, p.length, RunsIn.sequential p⟩

def iterate (p : Timed W) : ℕ → Timed W
  | 0 => idle
  | n + 1 => (p.iterate n).serial p

@[simp] theorem repeat_length (p : Timed W) (n : ℕ) :
    (p.iterate n).gates.length = n * p.gates.length := by
  induction n with
  | zero => simp [iterate, idle]
  | succ n ih => simp only [iterate, serial, List.length_append, ih, Nat.succ_mul]

@[simp] theorem repeat_depth (p : Timed W) (n : ℕ) :
    (p.iterate n).depth = n * p.depth := by
  induction n with
  | zero => simp [iterate, idle]
  | succ n ih => simp only [iterate, serial, ih, Nat.succ_mul]

theorem repeat_eval [Fintype W] (p : Timed W) (n : ℕ) :
    Program.eval (p.iterate n).gates = Program.eval p.gates ^ n := by
  induction n with
  | zero => simp [iterate, idle]
  | succ n ih => simp only [iterate, serial, Program.eval_append, ih, pow_succ']

end Timed

/-- The four segments between, before and after the three child calls.
Each includes its routing and the appropriate label gates. -/
structure Surround (W : Type) [DecidableEq W] where
  enter : Timed W
  toInverse : Timed W
  toLast : Timed W
  leave : Timed W

namespace Surround

def fill (C : Surround W) (F I : Timed W) : Timed W :=
  C.enter.serial (F.serial (C.toInverse.serial
    (I.reverse.serial (C.toLast.serial (F.serial C.leave)))))

def localGates (C : Surround W) : ℕ :=
  C.enter.gates.length + C.toInverse.gates.length + C.toLast.gates.length + C.leave.gates.length

def localDepth (C : Surround W) : ℕ :=
  C.enter.depth + C.toInverse.depth + C.toLast.depth + C.leave.depth

theorem fill_length (C : Surround W) (F I : Timed W) :
    (C.fill F I).gates.length = C.localGates + 2 * F.gates.length + I.gates.length := by
  simp only [fill, Timed.serial, Timed.reverse, List.length_append, Program.length_inverse, localGates]
  omega

theorem fill_depth (C : Surround W) (F I : Timed W) :
    (C.fill F I).depth = C.localDepth + 2 * F.depth + I.depth := by
  simp only [fill, Timed.serial, Timed.reverse, localDepth]
  omega

/-- Chronological execution of the same list counted by `fill_length`. -/
theorem fill_eval [Fintype W] (C : Surround W) (F I : Timed W) :
    Program.eval (C.fill F I).gates =
      Program.eval C.leave.gates * Program.eval F.gates * Program.eval C.toLast.gates *
      (Program.eval I.gates)ᴴ * Program.eval C.toInverse.gates * Program.eval F.gates *
      Program.eval C.enter.gates := by
  simp only [fill, Timed.serial, Timed.reverse, Program.eval_append, Program.eval_inverse]

end Surround

/-- Addresses are static. The last split is at the head of the list. -/
inductive Branch where
  | forward
  | inverse
  deriving DecidableEq, Repr

abbrev Path := List Branch

/-- Actual per-node programs on a shared table and scratch stack. -/
structure TreeCode (W : Type) [DecidableEq W] where
  leaf : Path → ℕ → Timed W
  split : Path → ℕ → Surround W

namespace TreeCode

/-- Empty tables generate no gates. A nonempty terminal uses one leaf sweep. -/
def compile (C : TreeCode W) : Path → Schedule → Timed W
  | p, .terminal S => if S = 0 then .idle else C.leaf p S
  | p, .split S F I =>
    if S = 0 then .idle else
      (C.split p S).fill (C.compile (.forward :: p) F) (C.compile (.inverse :: p) I)

theorem compile_empty (C : TreeCode W) (p : Path) :
    C.compile p (.terminal 0) = .idle := by simp [compile]

theorem compile_leaf (C : TreeCode W) (p : Path) (S : ℕ) (hs : 0 < S) :
    C.compile p (.terminal S) = C.leaf p S := by simp [compile, hs.ne']

theorem compile_split (C : TreeCode W) (p : Path) (S : ℕ) (F I : Schedule) (hs : 0 < S) :
    C.compile p (.split S F I) =
      (C.split p S).fill (C.compile (.forward :: p) F) (C.compile (.inverse :: p) I) := by
  simp [compile, hs.ne']

/-- Compute the maximum local gate count per reserved slot. This is a function
of the actual gate tables, so the cost cannot be selected independently. -/
def gateRate (C : TreeCode W) : Path → Schedule → ℕ
  | p, .terminal S => (C.leaf p S).gates.length ⌈/⌉ S
  | p, .split S F I => max ((C.split p S).localGates ⌈/⌉ S)
      (max (C.gateRate (.forward :: p) F) (C.gateRate (.inverse :: p) I))

/-- Maximum of the certified depths of the local processing stages. -/
def depthRate (C : TreeCode W) : Path → Schedule → ℕ
  | p, .terminal S => (C.leaf p S).depth
  | p, .split S F I => max (C.split p S).localDepth
      (max (C.depthRate (.forward :: p) F) (C.depthRate (.inverse :: p) I))

theorem compile_counts (C : TreeCode W) (p : Path) (A : Schedule) {g d : ℕ}
    (hg : C.gateRate p A ≤ g) (hd : C.depthRate p A ≤ d) :
    (C.compile p A).gates.length ≤ A.volume * g ∧
    (C.compile p A).depth ≤ A.visits * d := by
  induction A generalizing p with
  | terminal S =>
    by_cases hs : S = 0
    · subst S; simp [compile_empty, Timed.idle]
    · rw [compile_leaf _ _ _ (Nat.pos_of_ne_zero hs), Schedule.volume, Schedule.visits, one_mul]
      exact ⟨(ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero hs)).mp hg, hd⟩
  | split S F I ihf ihi =>
    by_cases hs : S = 0
    · subst S; simp [compile, Timed.idle]
    have hs' := Nat.pos_of_ne_zero hs
    simp only [gateRate, max_le_iff] at hg
    simp only [depthRate, max_le_iff] at hd
    obtain ⟨hgf, hdf⟩ := ihf _ hg.2.1 hd.2.1
    obtain ⟨hgi, hdi⟩ := ihi _ hg.2.2 hd.2.2
    have hg0 := (ceilDiv_le_iff_le_mul hs').mp hg.1
    rw [compile_split _ _ _ _ _ hs', Surround.fill_length, Surround.fill_depth,
      Schedule.volume, Schedule.visits]
    simp only [add_mul, mul_assoc, one_mul]
    exact ⟨Nat.add_le_add (Nat.add_le_add hg0 (Nat.mul_le_mul_left _ hgf)) hgi,
      Nat.add_le_add (Nat.add_le_add hd.1 (Nat.mul_le_mul_left _ hdf)) hdi⟩

theorem compile_bounds (C : TreeCode W) (p : Path) (A : Schedule) :
    (C.compile p A).gates.length ≤ A.volume * C.gateRate p A ∧
    RunsIn (C.compile p A).gates (A.visits * C.depthRate p A) := by
  have h := C.compile_counts p A le_rfl le_rfl
  exact ⟨h.1, (C.compile p A).runs.weaken h.2⟩

end TreeCode

end CoulombDynamics.Partition
