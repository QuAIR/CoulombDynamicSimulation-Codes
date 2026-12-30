module

public import CoulombDynamics.Partition.ExchangeKeys
public import CoulombDynamics.Workspace.Routing.CopyRows

/-!
# Physical layout of the partial scatter

Both sort arrays retain their own keys and comparison tapes. The
unsorted key and payload array is the only input or output register.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Exchange

open Workspace Workspace.Routing Workspace.Borrow Execution
set_option synthInstance.maxSize 2048

variable {k w : ℕ} {I : Type}

abbrev Bank (k w : ℕ) (I : Type) := SortWires k (wide k w) I
abbrev Scratch (k w : ℕ) (I : Type) := Bank k w I ⊕ Bank k w I
abbrev Wires (k w : ℕ) (I : Type) := Data k (w+1) I ⊕ Scratch k w I
abbrev Payload (k : ℕ) (I : Type) := Index (k+1) × I

def state (w : ℕ) (x : Rows (k+1) ℕ) (y : Rows (k+1) (Bits I))
    (a b : Bits (Bank k w I)) : Bits (Wires k w I) :=
  triple (Function.uncurry (packet (w+1) x y)) a b

def input (w : ℕ) (x : Rows (k+1) ℕ) (y : Rows (k+1) (Bits I)) : Bits (Wires k w I) :=
  Sum.elim (Function.uncurry (packet (w+1) x y)) 0

theorem input_state (w : ℕ) (x : Rows (k+1) ℕ) (y : Rows (k+1) (Bits I)) :
    input w x y = state w x y 0 0 := by
  funext i
  rcases i with _|_|_ <;> rfl

def setup (w : ℕ) (x : Rows (k+1) ℕ) (y a b : Rows (k+1) (Bits I)) : Bits (Wires k w I) :=
  state w x y (Routing.input (wide k w) (stableKey x) a)
    (Routing.input (wide k w) (stableKey (toggle ∘ x)) b)

def positionPort (i : Index (k+1)) : Local k w ↪ Wires k w I where
  toFun
    | .inl a => .inl (i,.inl a)
    | .inr (.inl (.inl a)) => .inr (.inl (.inl (i,.inl a)))
    | .inr (.inl (.inr a)) => .inr (.inr (.inl (i,.inl a)))
    | .inr (.inr a) => Empty.elim a
  inj' := by
    rintro (a|((a|a)|⟨⟩)) (b|((b|b)|⟨⟩)) h <;>
      first | exact Empty.elim ‹Empty› | simp_all

theorem ports_apart (i j : Index (k+1)) (h : i ≠ j) :
    Apart (positionPort (w := w) (I := I) i) (positionPort j) := by
  rintro (a|((a|a)|⟨⟩)) (b|((b|b)|⟨⟩)) <;>
    first | exact Empty.elim ‹Empty› | simp [positionPort,h]

def keyCode (k w : ℕ) (I : Type) : Code (Wires k w I) :=
  across positionPort (localCode w)

theorem key_length (k w : ℕ) (I : Type) :
    (keyCode k w I).length ≤ 2^(k+1) * (4 * wide k w) := by
  simpa only [keyCode,Index,Fintype.card_fin] using
    across_length (positionPort (w := w) (k := k) (I := I)) (localCode w)
      (fun i => (local_length w i).le)

theorem key_depth (k w : ℕ) (I : Type) [DecidableEq I] :
    RunsIn (Code.compile (keyCode k w I)) (4 * wide k w) :=
  across_depth _ _ ports_apart (fun i => (local_length w i).le)

variable [Fintype I] [DecidableEq I]

theorem key_moves (w : ℕ) (x : Rows (k+1) ℕ) (y : Rows (k+1) (Bits I)) :
    Moves (keyCode k w I) (input w x y) (setup w x y 0 0) := by
  apply across_moves _ _ ports_apart
  · intro i
    convert local_moves w i (x i) using 1 <;>
      funext j <;> rcases j with a|((a|a)|⟨⟩) <;> first | exact Empty.elim ‹Empty› | rfl
  rintro (⟨i,a|a⟩|((⟨i,a|a⟩|b)|(⟨i,a|a⟩|b))) h
  · exact False.elim (h i ⟨.inl a,rfl⟩)
  · rfl
  · exact False.elim (h i ⟨.inr (.inl (.inl a)),rfl⟩)
  · rfl
  · rfl
  · exact False.elim (h i ⟨.inr (.inl (.inr a)),rfl⟩)
  · rfl
  · rfl

end CoulombDynamics.Partition.Exchange
