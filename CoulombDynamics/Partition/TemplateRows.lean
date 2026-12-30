module

public import CoulombDynamics.Partition.ParcelMatch

/-!
# A child array between the two exchanges
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Layout

open Execution
open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g N S w : ℕ} {J V σ : Type} (A : Layout N S J V) (D : System n m g N w σ V)

def bare (w m g : ℕ) : Bits (Array S w m g) :=
  Function.uncurry fun i => Sum.elim (A.template w i) 0

theorem bare_row (w m g : ℕ) (j : J) (q : Fin (A.len j)) :
    Function.curry (A.bare w m g) (A.cells.atRow j q) = A.erase w m g j q := by
  change Sum.elim (A.template w (A.cells.atRow j q)) (0 : Bits _) = _
  rw [template,A.cells.tabulate_row]
  rfl

theorem bare_gap (w m g : ℕ) (i : Fin S) (hi : A.cells.gap i) :
    Function.curry (A.bare w m g) i = 0 := by
  change Sum.elim (A.template w i) (0 : Bits _) = _
  rw [template,A.cells.tabulate_gap _ _ hi]
  funext a; cases a <;> rfl

theorem bare_parcel (i : Fin S) :
    Function.curry (A.bare w m g) i ∘ parcel = 0 := by
  rcases A.cells.cases_row i with hg|⟨j,q,rfl⟩
  · rw [A.bare_gap _ _ _ _ hg]
    rfl
  rw [A.bare_row]
  exact parcel_blank _ _ _ _

theorem bare_rest (x : A.States D) (i : Fin S) (a : Row w m g) (ha : a ∉ Set.range parcel) :
    A.write D x (i,a) = A.bare w m g (i,a) := by
  change _ = Function.curry (A.bare w m g) i a
  rcases A.cells.cases_row i with hg|⟨j,q,rfl⟩
  · rw [write,A.cells.write_gap _ hg,A.bare_gap _ _ _ _ hg]
    rfl
  rw [write_row,A.bare_row]
  exact A.packet_outside D x j q _ ha

end CoulombDynamics.Partition.Window.Layout
