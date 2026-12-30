module

public import CoulombDynamics.Uniform.Rotation.Local
public import CoulombDynamics.Execution.Perturb

/-!
# The finite instruction tape and its interpretation on the same wires
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open CoulombDynamics.Frame

inductive Opcode (W : Type)
  | unary (target : W)
  | binary (target control : W) (different : target ≠ control) (sense : Bit)

variable {W : Type} {b : ℕ}

def shape : Instruction W → Opcode W
  | .one t _ => .unary t
  | .two t c h s _ => .binary t c h s

abbrev Entry (W : Type) (b : ℕ) := Opcode W × Digits b

def read (x : Entry W b) : Instruction W :=
  match x.1 with
  | .unary t => .one t x.2.pulse
  | .binary t c h s => .two t c h s x.2.pulse

def put (i : Instruction W) (v : Reading b (original i).angle) : Entry W b :=
  (shape i,pack (original i) v)

theorem put_read (i : Instruction W) (v : Reading b (original i).angle) :
    read (put i v) = approximate i (pack (original i) v) := by
  cases i <;> rfl

def run (tape : List (Entry W b)) := Code.compile (tape.map read)

/-- A witness records which exact instruction each finite entry implements.
Rounding choices may vary between occurrences. -/
inductive Transcript (b : ℕ) : Code W → List (Entry W b) → Prop
  | nil : Transcript b [] []
  | cons {p : Code W} {t : List (Entry W b)} (i : Instruction W)
      (v : Reading b (original i).angle) (h : Transcript b p t) :
      Transcript b (i::p) (put i v::t)

namespace Transcript

variable {t : List (Entry W b)} {p : Code W}

theorem length (h : Transcript b p t) : t.length = p.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

theorem pointwise [Fintype W] [DecidableEq W] (h : Transcript b p t) :
    Execution.Pointwise (unitError b) (Code.compile p) (run t) := by
  induction h with
  | nil => exact .nil
  | cons i v _ ih =>
    simp only [run,List.map_cons,Code.compile_cons,put_read]
    exact .cons (support_eq _ _) (gate_bound i v) ih

theorem exists_tape (b : ℕ) (p : Code W) : ∃ t, Transcript b p t := by
  induction p with
  | nil => exact ⟨[],.nil⟩
  | cons i p ih =>
    obtain ⟨t,h⟩ := ih
    exact ⟨_,.cons i (.ofFloor _ _) h⟩

end Transcript

theorem tape_of_source [Fintype W] [DecidableEq W] {p : Program W} (h : Program.Sourced p) (b : ℕ) :
    ∃ t : List (Entry W b), t.length = p.length ∧
      Execution.Pointwise (unitError b) p (run t) := by
  obtain ⟨q,rfl⟩ := h.code
  obtain ⟨t,ht⟩ := Transcript.exists_tape b q
  exact ⟨t,ht.length.trans (Code.length_compile _).symm,ht.pointwise⟩

end CoulombDynamics.Uniform.Rotation
