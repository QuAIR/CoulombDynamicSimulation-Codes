module

public import CoulombDynamics.Leaf.Switched

/-!
# Identifying the padded sequence on every coin string

Sorting only the selected prefix preserves repeated times. All
remaining positions are identities, including padding beyond the
last accepted order.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace

namespace Query

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  {b p c : ℕ} (Q : Code (Cell D A b))

theorem time_bound (u : Grid.Coins p (2^b) (2^c)) {t : ℕ} (ht : t ∈ Grid.times u) :
    t < 2^b := by
  rw [Grid.times, (Grid.sort_perm _).mem_iff] at ht
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take ht)
  exact (u.2.1 j).isLt

theorem selectedWord_eq (i : Fin (p+1)) (x : Coin p b c) :
    selectedWord Q i x =
      let u := Grid.coinEquiv p b c x
      if h : i.val < (Grid.times u).length then call Q (Grid.times u)[i.val] else 1 := by
  unfold selectedWord chosen
  rw [Workspace.Sampling.run_step]
  dsimp only
  let u := Grid.coinEquiv p b c x
  by_cases h : i.val < (Grid.times u).length
  · have ht := time_bound u (List.getElem_mem h)
    simp only [u] at h ht
    simp only [h, ite_true, dite_eq_left, List.getElem?_eq_getElem h, Option.getD_some]
    change call Q (value (digits b (Grid.times (Grid.coinEquiv p b c x))[i.val])) = _
    rw [value_digits, Nat.mod_eq_of_lt ht]
  · simp only [u] at h
    simp [h]

theorem words_eq (x : Coin p b c) :
    List.ofFn (fun i => selectedWord Q (p := p) i x) =
      Grid.words (call Q) (Grid.coinEquiv p b c x) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, Grid.words_length]
  intro i hi hj
  rw [List.getElem_ofFn, selectedWord_eq]
  dsimp only
  unfold Grid.words at hj ⊢
  split
  next h =>
    rw [List.getElem_append_left, List.getElem_map]
    simpa only [List.length_map] using h
  next h =>
    rw [List.getElem_append_right, List.getElem_replicate]
    simpa only [List.length_map] using le_of_not_gt h

end Query
end CoulombDynamics.Leaf
