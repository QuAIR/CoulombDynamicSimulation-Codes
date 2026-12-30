module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Permutation
public import CoulombDynamics.Workspace.Routing.Across
public import CoulombDynamics.Workspace.Routing.Reverse
public import CoulombDynamics.Workspace.Borrow.Equal

/-!
# A reversible compare-exchange switch

The comparison is computed from the two keys alone, using the little
endian ripple network. Its temporaries are cleared before the controlled
swap. The one retained comparison bit can undo the switch after the
payload has been modified.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow Function.Embedding

variable {w : ℕ} {I : Type}

abbrev Cell (w : ℕ) (I : Type) := Fin w ⊕ I

abbrev Temp (w : ℕ) := Unit ⊕ (Network.ge w).Mem

abbrev Aux (w : ℕ) := Unit ⊕ Temp w

abbrev Switch (w : ℕ) (I : Type) := (Cell w I ⊕ Cell w I) ⊕ Aux w

def pairKeys : ((Fin w ⊕ Fin w) ⊕ Aux w) ↪ Switch w I :=
  sumMap (sumMap inl inl) (Function.Embedding.refl _)

def gateBit (w : ℕ) : Aux w := .inl ()

def switching (w : ℕ) (I : Type) [Fintype I] [Address I] : Code (Switch w I) :=
  Code.onWires pairKeys (Network.ge w).xorOut ++
    atBit (gateBit w) 1 (swapRows (Cell w I))

def switchCost (w d : ℕ) := 26*w^2 + 144*w + 15 + 15*(w+d)

theorem aux_card (w : ℕ) : Fintype.card (Aux w) ≤ 13*w^2 + 72*w + 9 := by
  have hh := (Network.ge w).memory_le.trans (Network.size_ge w)
  simp only [Aux, Temp, Fintype.card_sum, Fintype.card_unit]
  change 1 + (1 + (Network.ge w).memory) ≤ _
  omega

theorem switching_length (w : ℕ) (I : Type) [Fintype I] [Address I] :
    (switching w I).length ≤ switchCost w (Fintype.card I) := by
  have hh := (Network.ge w).cost_le.trans (Network.size_ge w)
  have hs := (atBit_length (gateBit w) 1 (swapRows (Cell w I))).trans
    (Nat.mul_le_mul_left _ (swapRows_length _))
  simp only [Cell, Fintype.card_sum, Fintype.card_fin] at hs
  rw [switching, List.length_append, Code.length_onWires, Network.length_xorOut, Fintype.card_unit]
  unfold switchCost Cell
  omega

def decision (w : ℕ) (b : Bit) : Bits (Aux w) := Sum.elim (fun _ => b) 0

def key (x : Bits (Cell w I)) : Word w := x ∘ Sum.inl

variable [Fintype I] [Address I] [DecidableEq I]

omit [Address I] in
theorem compare_moves (x y : Bits (Cell w I)) :
    Moves (Code.onWires pairKeys (Network.ge w).xorOut) (Sum.elim (Sum.elim x y) 0)
      (Sum.elim (Sum.elim x y) (decision w (flag (value (key x)) (value (key y))))) := by
  apply Moves.onWires
  · convert (Network.ge w).cleanOut_moves (Sum.elim (key x) (key y)) using 1
    · funext j
      rcases j with (i|i)|j|j <;> rfl
    funext j
    rcases j with (i|i)|j|j
    · rfl
    · rfl
    · cases j
      exact (Network.run_ge (key x) (key y)).symm
    rfl
  rw [rest_eq_iff]
  rintro (i|j) h
  · rfl
  exact False.elim (h ⟨.inr j,rfl⟩)

theorem switching_moves (x y : Bits (Cell w I)) :
    let b := flag (value (key x)) (value (key y))
    Moves (switching w I) (Sum.elim (Sum.elim x y) 0)
      (Sum.elim (Sum.elim (if b = 1 then y else x) (if b = 1 then x else y)) (decision w b)) := by
  intro b
  unfold switching
  refine (compare_moves x y).append ?_
  by_cases h : b = 1
  · rw [ite_eq_left h, ite_eq_left h]
    exact atBit_active (swapRows_moves x y) h
  rw [ite_eq_right h, ite_eq_right h]
  exact atBit_inactive _ _ h

end CoulombDynamics.Workspace.Routing
