module

public import CoulombDynamics.Partition.Stencil

/-!
# The exact template exchange
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Split

open Execution ColorWord
open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g N Q P w S R W : ℕ} {J V σ : Type} [Fintype J] {ξ T : ℝ}
  {A : Layout N S J V} (F : Split A Q R)

theorem needed_exists (hQ : 4 ≤ Q) (j : J) (q : Fin (A.len j)) (h : F.needed j q) :
    A.cells.atRow j q ∈ Set.range F.fromForm := by
  have hb := F.blockSize_pos hQ j h.1
  have ht := (Nat.div_lt_iff_lt_mul hb).mpr h.2
  let u : ZMod (F.fan j) := ↑(q.val / F.blockSize j)
  have hu : u.val = q.val / F.blockSize j := by
    rw [show u = _ from rfl,ZMod.val_natCast,Nat.mod_eq_of_lt ht]
  let i : F.Next := ⟨⟨j,h.1⟩,u⟩
  have hi : q.val % F.blockSize j < (F.span i).slots N :=
    (Nat.mod_lt _ hb).trans_eq (F.span_len i).symm
  let z : F.Forms := ⟨i,⟨q.val % F.blockSize j,hi⟩⟩
  refine ⟨z,congrArg (A.cells.atRow j) (Fin.ext ?_)⟩
  change u.val * F.blockSize j + q.val % F.blockSize j = q.val
  rw [hu,Nat.mul_comm,Nat.div_add_mod]

theorem form_empty (hQ : 4 ≤ Q) (w : ℕ) (i : Fin S) (hi : i ∉ Set.range F.fromForm) :
    F.formCodes i = 0 ∧ F.sketches w i = 0 := by
  rcases A.cells.cases_row i with hg|⟨j,q,rfl⟩
  · exact ⟨A.cells.tabulate_gap _ _ hg,A.cells.tabulate_gap _ _ hg⟩
  have hn := mt (F.needed_exists hQ j q) hi
  rw [formCodes,A.cells.tabulate_row,formCode,ite_eq_right hn,sketches,A.cells.tabulate_row,
    sketch,ite_eq_right hn]
  exact ⟨rfl,rfl⟩

variable {D : System n m g N w σ V} (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ) (ha : A.Valid D Q P W ξ T)

theorem form_match :
    Transit.Match Fin.val F.formCodes (F.sketches w) 0
      0 ((F.child hQ hξ ha).template w) := by
  refine Transit.match_links F.fromForm (F.blocks hQ).index Fin.val_injective ?_ ?_ ?_
  · intro z
    refine ⟨F.formCode_at hQ z,rfl,?_⟩
    rw [F.sketch_at]
    exact (F.blocks hQ).tabulate_row 0 ((F.child hQ hξ ha).outline w) z.1 z.2
  · intro i hi
    obtain ⟨he,hg⟩ := F.form_empty hQ w i hi
    exact ⟨he,hg.symm⟩
  intro i hi
  rcases (F.blocks hQ).cases_row i with hg|⟨j,q,rfl⟩
  · exact (F.blocks hQ).tabulate_gap _ _ hg
  exact False.elim (hi ⟨⟨j,q⟩,rfl⟩)

end CoulombDynamics.Partition.Window.Split
