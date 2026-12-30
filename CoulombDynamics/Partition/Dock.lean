module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Literals

/-!
# Swapping an array into a prescribed set of work wires

The unoccupied wires are initialized coherently from a fixed literal.
Both initialization and transfer have constant parallel depth.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Dock

open Execution Workspace Workspace.Routing Workspace.Borrow

variable {P W : Type}

def one (i : W) : (Empty ⊕ Unit ⊕ Empty) ↪ W where
  toFun
    | .inl j => j.elim
    | .inr (.inl _) => i
    | .inr (.inr j) => j.elim
  inj' := by rintro (x|x|x) (y|y|y) h <;> first | exact Empty.elim ‹Empty› | simp

theorem apart (i j : W) (h : i ≠ j) : Apart (one i) (one j) := by
  rintro (a|a|a) (b|b|b) <;> first | exact Empty.elim ‹Empty› | exact h

def init [Fintype W] [Address W] (z : Bits W) : Code W := across one (fun i => Parallel.literal (z i))

theorem init_moves [Fintype W] [Address W] [DecidableEq W] (z : Bits W) : Moves (init z) 0 z := by
  apply across_moves _ _ apart
  · intro i
    convert Parallel.literal_moves (z i) using 1 <;>
      funext j <;> rcases j with j|j|j <;> first | exact Empty.elim ‹Empty› | rfl
  exact fun i hi => False.elim (hi i ⟨.inr (.inl ()),rfl⟩)

variable [Fintype P] [Address P] [Fintype W] [Address W] (e : P ↪ W) (z : Bits W)

def openBank : Code (P ⊕ W) :=
  Code.onWires Function.Embedding.inr (init z) ++
    Code.onWires (Function.Embedding.sumMap (Function.Embedding.refl P) e) (swapRows P)

theorem length : (openBank e z).length ≤ Fintype.card W + 3 * Fintype.card P := by
  simp only [openBank,List.length_append, Code.length_onWires]
  refine Nat.add_le_add ?_ (swapRows_length _)
  simpa only [init,Nat.mul_one] using across_length one (fun i => Parallel.literal (z i))
    (d := 1) (by intro i; simp [Parallel.literal])

variable [DecidableEq P] [DecidableEq W]

theorem depth : RunsIn (Code.compile (openBank e z)) 4 := by
  simp only [openBank,Code.compile_append,Code.compile_onWires]
  have hi : RunsIn (Code.compile (init z)) 1 :=
    across_depth _ _ apart (fun i => by simp [Parallel.literal])
  exact (hi.map _).serial ((swapRows_depth _).map _)

theorem moves (x : Bits P) (y : Bits W) (hz : z ∘ e = 0)
    (hx : y ∘ e = x) (hr : ∀ j, j ∉ Set.range e → y j = z j) :
    Moves (openBank e z) (Sum.elim x 0) (Sum.elim 0 y) := by
  refine Moves.append (y := Sum.elim x z) ?_ ?_
  · apply Moves.onWires
    · exact init_moves z
    rw [rest_eq_iff]
    rintro (j|j) h
    · rfl
    exact False.elim (h ⟨j,rfl⟩)
  apply Moves.onWires
  · convert swapRows_moves x 0 using 1
    · funext i
      rcases i with j|j
      · rfl
      exact congrFun hz j
    funext i
    rcases i with j|j
    · rfl
    exact congrFun hx j
  rw [rest_eq_iff]
  rintro (j|j) h
  · exact False.elim (h ⟨.inl j,rfl⟩)
  exact hr j (by rintro ⟨k,rfl⟩; exact h ⟨.inr k,rfl⟩)

end CoulombDynamics.Partition.Dock
