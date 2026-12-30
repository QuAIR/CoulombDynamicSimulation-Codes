module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.ExchangeLayout

/-!
# Staging the payload for the two stable arrays

The first and second arrays are sorted by independently computed
comparison histories. All three payload swaps have depth three.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Exchange

open Workspace Workspace.Routing Workspace.Borrow Execution
set_option synthInstance.maxSize 2048

variable {k w : ℕ} {I : Type}

def transfer (right : Bool) : (Payload k I ⊕ Payload k I) ↪ Wires k w I where
  toFun
    | .inl (i,j) => .inl (i,.inr j)
    | .inr (i,j) => if right then .inr (.inr (.inl (i,.inr j)))
      else .inr (.inl (.inl (i,.inr j)))
  inj' := by
    rintro (⟨i,a⟩|⟨i,a⟩) (⟨j,b⟩|⟨j,b⟩) h <;> cases right <;> simp_all

def bridge : (Payload k I ⊕ Payload k I) ↪ Wires k w I where
  toFun
    | .inl (i,j) => .inr (.inl (.inl (i,.inr j)))
    | .inr (i,j) => .inr (.inr (.inl (i,.inr j)))
  inj' := by
    rintro (⟨i,a⟩|⟨i,a⟩) (⟨j,b⟩|⟨j,b⟩) h <;> simp_all

def loadSide (w : ℕ) (x : Rows (k+1) ℕ) (y : Rows (k+1) (Bits I)) (right : Bool) :=
  setup w x 0 (if right then 0 else y) (if right then y else 0)

def sorted (w : ℕ) (x : Rows (k+1) ℕ) (a b : Rows (k+1) (Bits I)) :=
  state w x 0 (Routing.output (wide k w) (stableKey x) a)
    (Routing.output (wide k w) (stableKey (toggle ∘ x)) b)

variable [Fintype I] [Address I] [DecidableEq I]

theorem transfer_moves (w : ℕ) (x : Rows (k+1) ℕ) (y : Rows (k+1) (Bits I)) (right : Bool) :
    Moves (Code.onWires (transfer right) (swapRows (Payload k I)))
      (setup w x y 0 0) (loadSide w x y right) := by
  apply Moves.onWires
  · convert swapRows_moves (Function.uncurry y) 0 using 1 <;>
      funext j <;> rcases j with ⟨i,a⟩ | ⟨i,a⟩ <;> cases right <;> rfl
  rw [rest_eq_iff]
  rintro (⟨i,a|a⟩|((⟨i,a|a⟩|b)|(⟨i,a|a⟩|b))) h
  · rfl
  · exact False.elim (h ⟨.inl (i,a),rfl⟩)
  · rfl
  · cases right
    · exact False.elim (h ⟨.inr (i,a),rfl⟩)
    · rfl
  · rfl
  · rfl
  · cases right
    · rfl
    · exact False.elim (h ⟨.inr (i,a),rfl⟩)
  · rfl

theorem bridge_moves (w : ℕ) (x : Rows (k+1) ℕ) (a b : Rows (k+1) (Bits I)) :
    Moves (Code.onWires bridge (swapRows (Payload k I))) (sorted w x a b) (sorted w x b a) := by
  apply Moves.onWires
  · convert swapRows_moves (Function.uncurry a) (Function.uncurry b) using 1 <;>
      funext j <;> rcases j with ⟨i,d⟩ | ⟨i,d⟩ <;> rfl
  rw [rest_eq_iff]
  rintro (a|((⟨i,d|d⟩|u)|(⟨i,d|d⟩|u))) h
  · rfl
  · rfl
  · exact False.elim (h ⟨.inl (i,d),rfl⟩)
  · rfl
  · rfl
  · exact False.elim (h ⟨.inr (i,d),rfl⟩)
  · rfl

def both (k w : ℕ) (I : Type) [Fintype I] [Address I] : Code (Wires k w I) :=
  Code.onWires (Function.Embedding.inl.trans Function.Embedding.inr)
    (sortCircuit k (wide k w) I) ++
  Code.onWires (Function.Embedding.inr.trans Function.Embedding.inr)
    (sortCircuit k (wide k w) I)

theorem both_moves (x : Rows (k+1) ℕ) (hx : ∀ i, x i < 2^(w+1)) (a b : Rows (k+1) (Bits I)) :
    Moves (both k w I) (setup w x 0 a b)
      (sorted w x (a ∘ (rank (stableKey x)).symm)
        (b ∘ (rank (stableKey (toggle ∘ x))).symm)) := by
  let s := state w x (0 : Rows (k+1) (Bits I))
    (Routing.output (wide k w) (stableKey x) (a ∘ (rank (stableKey x)).symm))
    (Routing.input (wide k w) (stableKey (toggle ∘ x)) b)
  refine Moves.append (y := s) ?_ ?_
  · apply Moves.onWires
    · exact (sort_stable x hx a).1
    rw [rest_eq_iff]
    rintro (d|d|d) hd
    · rfl
    · exact False.elim (hd ⟨d,rfl⟩)
    · rfl
  apply Moves.onWires
  · exact (sort_stable (toggle ∘ x) (fun i => toggle_lt (hx i)) b).1
  rw [rest_eq_iff]
  rintro (d|d|d) hd
  · rfl
  · rfl
  · exact False.elim (hd ⟨d,rfl⟩)

end CoulombDynamics.Partition.Exchange
