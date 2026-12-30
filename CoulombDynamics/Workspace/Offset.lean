module

public import CoulombDynamics.Workspace.InPlace
public import CoulombDynamics.Workspace.Add

/-!
# In-place addition by a fixed offset
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution Borrow

variable {w : ℕ}

def offset (w k : ℕ) : Network (Fin w) (Fin w) :=
  ((route id).fork (constant _ (digits w k))).thenNet (add w)

theorem value_offset (x : Word w) (k : ℕ) :
    value ((offset w k).run x) = (value x + k) % 2^w := by
  rw [offset, run_thenNet, run_fork, run_route, Function.comp_id, run_constant,
    value_add, value_digits, Nat.add_mod_mod]

theorem run_offset (x : Word w) (k : ℕ) :
    (offset w k).run x = digits w (value x+k) := by
  apply value_injective
  rw [value_offset, value_digits]

theorem offset_inverse (x : Word w) (k : ℕ) (hk : k ≤ 2^w) :
    (offset w (2^w-k)).run ((offset w k).run x) = x := by
  apply value_injective
  rw [value_offset, value_offset, Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le hk,
    Nat.add_mod_right, Nat.mod_eq_of_lt (value_lt x)]

theorem size_offset (w k : ℕ) : (offset w k).size ≤ 12*w^2 + 65*w + 6 := by
  simp [offset]
  have := size_add w
  omega

abbrev Extra (w k : ℕ) := Scratch (offset w k) (offset w (2^w-k))

instance instDecidableEqExtra (w k : ℕ) : DecidableEq (Extra w k) := inferInstance

def translate (w k : ℕ) : Code (Fin w ⊕ Extra w k) :=
  inPlace (offset w k) (offset w (2^w-k))

theorem translate_moves (x : Word w) (k : ℕ) (hk : k ≤ 2^w) :
    Moves (translate w k) (Sum.elim x 0) (Sum.elim (digits w (value x+k)) 0) := by
  rw [← run_offset]
  exact inPlace_moves _ _ _ (offset_inverse x k hk)

theorem translate_length (w k : ℕ) :
    (translate w k).length ≤ 48*w^2 + 264*w + 24 := by
  rw [translate, length_inPlace, Fintype.card_fin]
  have h (k : ℕ) := (offset w k).cost_le.trans (size_offset w k)
  specialize h k
  have := (offset w (2^w-k)).cost_le.trans (size_offset w _)
  omega

theorem extra_card (w k : ℕ) : Fintype.card (Extra w k) ≤ 24*w^2 + 133*w + 12 := by
  unfold Extra
  rw [card_scratch, Fintype.card_fin]
  have := (offset w k).memory_le.trans (size_offset w _)
  have := (offset w (2^w-k)).memory_le.trans (size_offset w _)
  omega

end CoulombDynamics.Workspace.Network
