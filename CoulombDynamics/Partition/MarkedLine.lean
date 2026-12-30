module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.MacroIssue
public import CoulombDynamics.Execution.Labelled

/-!
# Numeric instructions carrying the original bounded source words

A local tag uses canonical wire positions 0 and 1. Its address vector
carries the current physical placement. Reverse execution negates the
label at the same time as it inverts the gate.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Macro

open Execution CoulombDynamics.Uniform

structure Note (w : ℕ) where
  line : Line
  tag : Tagged (Fin line.token.width) w
  agrees : stamp line.ports tag.gate = line

namespace Note

variable {D : Type} {w : ℕ}

theorem binary_stamp (f : D → ℕ) (t c : D) (h : t ≠ c) (b : Bit) (a : Pulse) :
    stamp (stamp f (binary t c h b a)).ports (binary (W:=Fin 2) 0 1 (by decide) b a) =
      stamp f (binary t c h b a) := by
  unfold stamp binary
  congr 1
  funext i
  fin_cases i <;> rfl

def move (f : D → ℕ) : Tagged D w → Note w
  | ⟨.one t a,h⟩ =>
    ⟨stamp f (unary t a),⟨Instruction.one (W:=Fin 1) 0 a,h⟩,rfl⟩
  | ⟨.two t c h b a,x⟩ =>
    ⟨stamp f (binary t c h b a),⟨Instruction.two (W:=Fin 2) 0 1 (by decide) b a,x⟩,binary_stamp f t c h b a⟩

theorem line_move (f : D → ℕ) (x : Tagged D w) :
    (move f x).line = stamp f x.gate := by
  rcases x with ⟨i,h⟩
  cases i <;> rfl

def inverse (x : Note w) : Note w :=
  ⟨x.line.inverse,x.tag.inverse,by
    change stamp x.line.ports x.tag.inverse.gate = _
    rw [Tagged.gate_inverse,stamp_inverse,x.agrees]⟩

def Good (D : Type) [Address D] (l : Line) : Prop :=
  (∀ i, l.ports i < Address.extent D) ∧
    (∀ i j, l.ports i = l.ports j → i = j)

instance (D : Type) [Address D] (l : Line) : Decidable (Good D l) := by
  unfold Good
  infer_instance

variable [Address D]

def place (D : Type) [Address D] (l : Line) (h : Good D l) : Fin l.token.width ↪ D :=
  ⟨fun i => Address.key.symm ⟨l.ports i,h.1 i⟩,by
    intro i j e
    exact h.2 i j (congrArg Fin.val (Address.key.symm.injective e))⟩

theorem place_eq (l : Line) (h : Good D l) : address ∘ place D l h = l.ports := by
  funext i
  change (Address.key (Address.key.symm ⟨l.ports i,h.1 i⟩)).val = _
  rw [Equiv.apply_symm_apply]

/-- The second branch is total on malformed input. No actual output
from the numerical driver takes that branch. -/
def recover (d : D) (x : Note w) : Tagged D w :=
  if h : Good D x.line then x.tag.map (place D x.line h)
  else ⟨.one d notPulse,Pulse.Label.flip w⟩

theorem good_stamp (g : Gate D) : Good D (stamp address g) :=
  ⟨fun i => (Address.key (g.wires i)).isLt,
    fun _ _ h => g.wires.injective (address_injective D h)⟩

theorem recover_gate (d : D) (x : Note w) (g : Gate D) (h : x.line = stamp address g) :
    (recover d x).gate = g := by
  have hg : Good D x.line := h.symm ▸ good_stamp g
  have hs : stamp address (recover d x).gate = stamp address g := by
    rw [recover,dite_eq_left hg,Tagged.gate_map,stamp_map,place_eq,x.agrees,h]
  have ht := congrArg (restore D) hs
  rwa [restore_stamp,restore_stamp,Option.some.injEq] at ht

omit [Address D] in
theorem map_move (f : D → ℕ) (s : Stream (Tagged D w)) :
    (s.map (move f)).map line = (s.map Tagged.gate).map (stamp f) := by
  rw [twice_map,twice_map,show line ∘ move f = stamp f ∘ Tagged.gate (w:=w) from
    funext (line_move f)]

end Note

end CoulombDynamics.Partition.Macro
