module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.PairCount

/-!
# Merging two independently partitioned halves

After the three reversals the circuit reads exactly the same input seed.
It can therefore uncompute the two loads even when the data have moved.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

set_option synthInstance.maxSize 2048

open Execution Borrow

variable {n m w u : ℕ} {I X : Type}

abbrev ArrayWires (n : ℕ) (I X : Type) (m w : ℕ) := (Fin n × I) ⊕ Board X m w

instance instDecidableEqArrayWires [DecidableEq X] [DecidableEq I] :
    DecidableEq (ArrayWires n I X m w) :=
  inferInstanceAs (DecidableEq ((Fin n × I) ⊕ Board X m w))

def middleAt : ControlledWires (Fin n × I) (Counts w) (midBudget w) ↪ ArrayWires n I X m w where
  toFun
    | .inl a => .inl a
    | .inr (.inl (.inl i)) => .inr (.inr (.inl (.inl (.inl i))))
    | .inr (.inl (.inr i)) => .inr (.inr (.inr (.inl (.inl (.inl i)))))
    | .inr (.inr a) => .inr (.inr (.inr (.inr a)))
  inj' := by rintro (a|(a|a)|a) (b|(b|b)|b) h <;> simp_all

def arrayState (m w : ℕ) (z : Bits X) (x : Fin n → Bits I) : Bits (ArrayWires n I X m w) :=
  triple (Function.uncurry x) z 0

variable [Fintype I] [Address I] [DecidableEq I] [Fintype X] [DecidableEq X] [NeZero n]
  (s : Fin u → Guard X m) (t : Fin (n-u) → Guard X m)

def fuse (w : ℕ) (I : Type) [Fintype I] [Address I] : Code (ArrayWires n I X m w) :=
  Code.onWires Function.Embedding.inr (capture s t w) ++ Code.onWires middleAt (cross n w u I) ++
    Code.inverse (Code.onWires Function.Embedding.inr (capture s t w))

def fuseCost (m w d : ℕ) :=
  2*tickCost m (w+1) + 3*reversalCost (endpointsBudget w) w d

theorem fuse_length (hu : u ≤ n) (w : ℕ) (I : Type) [Fintype I] [Address I] :
    (fuse s t w I).length ≤ n * fuseCost m w (Fintype.card I) := by
  rw [fuse,List.length_append,List.length_append,Code.length_inverse,Code.length_onWires,
    Code.length_onWires]
  have hh := capture_length s t w
  rw [Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le hu] at hh
  exact (Nat.add_le_add (Nat.add_le_add hh (cross_length ..)) hh).trans_eq
    (by unfold fuseCost; ring)

theorem fuse_moves (hu : u ≤ n) (hn : n < 2^w) (z : Bits X) (x : Fin n → Bits I) :
    Moves (fuse s t w I) (arrayState m w z x)
      (arrayState m w z (x ∘ middle (loadOf s z) u (loadOf t z))) := by
  have ha : loadOf s z ≤ u := by simpa using loadOf_le s z
  have hb : u+loadOf t z ≤ n := by
    have hh : loadOf t z ≤ n-u := by simpa using loadOf_le t z
    omega
  have hc := capture_moves s t w z
  refine ((hc.right (Function.uncurry x)).append ?_).append (hc.right _).inverse
  apply Moves.onWires
  · convert cross_moves ha hb hn x using 1 <;> funext i <;> rcases i with a|(a|a)|a <;> rfl
  rw [rest_eq_iff]
  rintro (a|a) h
  · exact False.elim (h ⟨.inl a,rfl⟩)
  rfl

end CoulombDynamics.Workspace.Routing
