module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.FastOutput

/-!
# Loading an entire array of constants in one layer
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Parallel

open Workspace Workspace.Borrow Workspace.Routing Execution

variable {I O : Type} {n a : ℕ}

def literalPort (j : O) : (Empty ⊕ Unit ⊕ Empty) ↪ (I ⊕ O ⊕ Empty) where
  toFun
    | .inl i => i.elim
    | .inr (.inl _) => .inr (.inl j)
    | .inr (.inr i) => i.elim
  inj' := by rintro (x|x|x) (y|y|y) h <;> first | exact Empty.elim ‹Empty› | simp

theorem literal_apart (i j : O) (h : i ≠ j) :
    Apart (literalPort (I := I) i) (literalPort j) := by
  rintro (a|a|a) (b|b|b) <;> first | exact Empty.elim ‹Empty› | simp [literalPort,h]

def literal (b : Bit) : Code (Empty ⊕ Unit ⊕ Empty) := load (fun _ => .literal b)

theorem literal_moves (b : Bit) :
    Moves (literal b) (triple 0 0 0) (triple 0 (fun _ => b) 0) := by
  simpa only [Moves, literal, Pi.zero_apply, zero_add, Source.read] using
    load_sends (fun _ : Unit => Source.literal b) (0 : Bits Empty) 0 (0 : Bits Empty)

variable [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]

def constants (I : Type) [Fintype I] [DecidableEq I] (r : Bits O) : Network I O where
  Mem := Empty
  run _ := r
  body := across literalPort (fun i => literal (r i))
  labelled := across_labelled literalPort _ (fun i =>
    load_labelled (S := Empty) (fun _ : Unit => (Source.literal (r i) : Source Empty)))
  correct x := by
    refine ⟨0, ?_⟩
    apply across_moves _ _ literal_apart
    · intro i
      convert literal_moves (r i) using 1 <;>
        funext j <;> rcases j with j|j|j <;> first | exact Empty.elim ‹Empty› | rfl
    rintro (i|j|e) h
    · rfl
    · exact False.elim (h j ⟨.inr (.inl ()),rfl⟩)
    · exact e.elim

theorem constants_run (r : Bits O) (x : Bits I) : (constants I r).run x = r := rfl

theorem constants_rate (I : Type) [Fintype I] [DecidableEq I] (r : Bits O)
    (hc : Fintype.card O ≤ n * a) (ha : 1 ≤ a) : Rate (constants I r) n a := by
  constructor
  · simp [Network.size, Network.cost, Network.memory, constants, across, length_sweep,
      literal]
    change Fintype.card O + Fintype.card Empty ≤ n * a
    rw [show Fintype.card Empty = 0 from Fintype.card_eq_zero, Nat.add_zero]
    exact hc
  · exact across_depth _ _ literal_apart (fun _ => by simp [literal,ha])

end CoulombDynamics.Partition.Parallel
