module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Nonzero
public import CoulombDynamics.Workspace.Offset

/-!
# Incrementing the failure counter of a compressed block product
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Counter

open Execution Borrow Network

abbrev Work (S : Type) [Fintype S] [Address S] (w : ℕ) := Extra w 1 ⊕ Fin (Fintype.card S+1)

def increment (S : Type) [Fintype S] [Address S] [DecidableEq S] (w : ℕ) :
    Code (S ⊕ Fin w ⊕ Work S w) :=
  gated S (translate w 1)

theorem increment_sends {S : Type} [Fintype S] [Address S] [DecidableEq S] {w : ℕ}
    (s : Bits S) (c : Word w) :
    Sends (Code.compile (increment S w)) (triple s c 0)
      (triple s (if s = 0 then c else digits w (value c+1)) 0) :=
  gated_moves (translate_moves c 1 (Nat.succ_le_of_lt (pow_pos (by decide) _))) s

theorem increment_length (S : Type) [Fintype S] [Address S] [DecidableEq S] (w : ℕ) :
    (increment S w).length ≤ 288*w^2 + 1584*w + 10*Fintype.card S + 146 := by
  rw [increment, gated, Code.length_onWires]
  have := length_unlessZero (translate w 1) (Fintype.card S)
  have := translate_length w 1
  omega

theorem card_work (S : Type) [Fintype S] [Address S] (w : ℕ) :
    Fintype.card (Work S w) ≤ 24*w^2 + 133*w + Fintype.card S + 13 := by
  unfold Work
  rw [Fintype.card_sum, Fintype.card_fin]
  have := extra_card w 1
  omega

end CoulombDynamics.Workspace.Counter
