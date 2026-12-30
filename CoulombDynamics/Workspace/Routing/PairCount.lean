module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Count
public import CoulombDynamics.Workspace.Routing.Middle

/-!
# Two counters and a common arithmetic pool

This bank is used at every internal node of the in-place partition. Both
scans read the original, immutable address tests.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

set_option synthInstance.maxSize 2048

open Execution Borrow

variable {X : Type} {m w : ℕ}

abbrev Register (m w : ℕ) := (Fin (w+1) ⊕ Network.Extra (w+1) 1) ⊕ Pool m

abbrev Scratch (m w : ℕ) := Register m w ⊕ Register m w ⊕ Pool (midBudget w)

abbrev Board (X : Type) (m w : ℕ) := X ⊕ Scratch m w

instance instDecidableEqBoard [DecidableEq X] : DecidableEq (Board X m w) :=
  inferInstanceAs (DecidableEq (X ⊕ Scratch m w))

def registerAt (odd : Bool) : CountWires X m (w+1) ↪ Board X m w where
  toFun
    | .inl a => if odd then .inr (.inr (.inl (.inl a))) else .inr (.inl (.inl a))
    | .inr (.inl i) => .inl i
    | .inr (.inr b) => if odd then .inr (.inr (.inl (.inr b))) else .inr (.inl (.inr b))
  inj' := by cases odd <;> rintro (a|a|a) (b|b|b) h <;> simp_all

def store (m w a : ℕ) : Bits (Register m w) := Sum.elim (Sum.elim (digits (w+1) a) 0) 0

def ready (m w : ℕ) (z : Bits X) (a b : ℕ) : Bits (Board X m w) :=
  Sum.elim z (triple (store m w a) (store m w b) 0)

theorem ready_zero (m w : ℕ) (z : Bits X) : ready m w z 0 0 = Sum.elim z 0 := by
  funext j
  rcases j with i|((i|i)|i)|((i|i)|i)|i <;> simp [ready,triple,store]

variable [Fintype X] [DecidableEq X] {L R : Type} [Fintype L] [Address L] [Fintype R] [Address R]
  (s : L → Guard X m) (t : R → Guard X m)

def capture (w : ℕ) : Code (Board X m w) :=
  Code.onWires (registerAt false) (countCode (w+1) s) ++
    Code.onWires (registerAt true) (countCode (w+1) t)

theorem capture_moves (w : ℕ) (z : Bits X) :
    Moves (capture s t w) (Sum.elim z 0) (ready m w z (loadOf s z) (loadOf t z)) := by
  rw [← ready_zero]
  have hm : Moves (Code.onWires (registerAt false) (countCode (w+1) s))
      (ready m w z 0 0) (ready m w z (loadOf s z) 0) := by
    apply Moves.onWires
    · convert count_moves (w+1) s z using 1 <;> funext j <;> rcases j with a|a|a <;> rfl
    rw [rest_eq_iff]
    rintro (a|(a|a)|a|a) h
    · rfl
    · exact False.elim (h ⟨.inl a,rfl⟩)
    · rfl
    · rfl
    rfl
  refine hm.append ?_
  apply Moves.onWires
  · convert count_moves (w+1) t z using 1 <;> funext j <;> rcases j with a|a|a <;> rfl
  rw [rest_eq_iff]
  rintro (a|a|(a|a)|a) h
  · rfl
  · rfl
  · exact False.elim (h ⟨.inl a,rfl⟩)
  · rfl
  rfl

theorem capture_length (w : ℕ) : (capture s t w).length ≤
    (Fintype.card L + Fintype.card R) * tickCost m (w+1) := by
  rw [capture,List.length_append,Code.length_onWires,Code.length_onWires,add_mul]
  exact Nat.add_le_add (count_length ..) (count_length ..)

def partitionMemory (m w : ℕ) :=
  2*((w+1) + (24*(w+1)^2 + 133*(w+1) + 12) + (m+2)) + midBudget w + 2

theorem scratch_size (m w : ℕ) : Fintype.card (Scratch m w) ≤ partitionMemory m w := by
  have hh := Network.extra_card (w+1) 1
  simp only [Scratch,Register,Fintype.card_sum,Pool,Fintype.card_unit,Fintype.card_fin,
    partitionMemory] at hh ⊢
  omega

end CoulombDynamics.Workspace.Routing
