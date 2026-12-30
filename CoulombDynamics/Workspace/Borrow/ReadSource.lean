module

public import CoulombDynamics.Workspace.Borrow.Addressing

/-!
# From input columns to the actual static packed row

The copy counts and cumulative counts are read-only. A lookup uses
binary search in the latter column and a single copy-count check.
-/

@[expose] public section

namespace CoulombDynamics.Workspace.Borrow.Lookup

open Model Execution CoulombDynamics.Partition
open CoulombDynamics.Uniform (replicaOrder)
open CoulombDynamics.Frame (ScalarSample)

variable {s w n b Q : ℕ} {p : Parameters} {T : ℝ}

/-- Recover a dependent pair, rejecting out-of-range coordinates. -/
def restore (d : Fin s → ℕ) : Option (ℕ × ℕ) → Option (Σ i : Fin s, Fin (d i))
  | none => none
  | some (i,k) =>
    if hi : i < s then
      if hk : k < d ⟨i,hi⟩ then some ⟨⟨i,hi⟩,⟨k,hk⟩⟩ else none
    else none

def readSource (d : Fin s → ℕ) (table : ℕ → ℕ) (w : ℕ) (j : ℕ) :=
  restore d (coordinates s w table j)

variable (r : ScalarSample p T b)

theorem restore_indices (x : r.Replica) : restore r.coarse.copies (indices r x) = x := by
  rcases x with _|⟨i,k⟩
  · rfl
  simp [restore,indices]

theorem readSource_eq (h : p.sources ≤ 2^Q) (j : Fin (Fintype.card r.Replica)) :
    readSource r.coarse.copies (Uniform.offset r.coarse.copies) Q j.val =
    (replicaOrder r).symm j := by
  rw [readSource,inverse r h,restore_indices]

theorem sources_le (n : ℕ) : p.sources ≤ r.records n := by
  let f : Fin p.sources → r.Replica := fun i => some ⟨i,⟨0,r.coarse.copies_pos i⟩⟩
  have h : Function.Injective f := by
    intro i j he
    exact congrArg Sigma.fst (Option.some.inj he)
  have h' := Fintype.card_le_of_injective f h
  rw [Fintype.card_fin] at h'
  exact h'.trans (by rw [ScalarSample.records,Frame.recordCount_eq]; omega)

/-- The static circuit data in terms of the input columns. -/
theorem row_eq (h : 2*r.records n ≤ 2^Q) (src : r.Replica → Bits (Window.Position w))
    (a : ℕ) :
    original (consecutive n r.Replica) src (catalog n (replicaOrder r)) a =
      row n (fun j => readSource r.coarse.copies (Uniform.offset r.coarse.copies) Q j.val) src a := by
  have h' := sources_le r n
  apply original_eq
  intro j
  rw [readSource_eq r (by omega),Equiv.apply_symm_apply]

end CoulombDynamics.Workspace.Borrow.Lookup
