module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Paint

/-!
# Writing a bit array by sequentially evaluated Boolean controls

All evaluations reuse one workspace, independent of the array length.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution

variable {X I : Type} {m : ℕ} [Fintype X] [DecidableEq X] [Fintype I] [Address I] [DecidableEq I]
    (g : I → Routing.Guard X m)

def fillOne (i : I) : Code (Routing.ControlledWires I X m) := (g i).control [.one i notPulse]

def fill : Code (Routing.ControlledWires I X m) := sweep (fillOne g)

omit [DecidableEq I] in
theorem fill_length : (fill g).length ≤ Fintype.card I * (4*m+2+5) := by
  have h (i : I) : (fillOne g i).length ≤ 4*m+2+5 := (g i).control_length _
  exact (flatMap_cost _ h (Address.entries _)).trans_eq (by simp)

omit [Address I] in
theorem fillOne_moves (i : I) (x : Bits X) (u : Bits I) :
    Moves (fillOne g i) (triple u x 0)
      (triple (Function.update u i (u i + (g i).bit x)) x 0) := by
  by_cases h : (g i).bit x = 1
  · rw [h,← bit_flip_add]
    exact (g i).active x h Moves.single
  have hz : (g i).bit x = 0 := by
    generalize (g i).bit x = y at h ⊢
    fin_cases y <;> simp_all
  rw [hz,add_zero,Function.update_eq_self]
  exact (g i).idle x h _ _

theorem fill_moves (x : Bits X) (u : Bits I) :
    Moves (fill g) (triple u x 0) (triple (fun i => u i + (g i).bit x) x 0) := by
  have hh (l : List I) (hl : l.Nodup) (y : Bits I) :
      Moves (sequential (fillOne g) l) (triple y x 0)
        (triple (fun i => y i + if i ∈ l then (g i).bit x else 0) x 0) := by
    induction l generalizing y with
    | nil => simp [sequential]
    | cons i l ih =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
      let z := Function.update y i (y i + (g i).bit x)
      have he : (fun j => z j + if j ∈ l then (g j).bit x else 0) =
          fun j => y j + if j ∈ i::l then (g j).bit x else 0 := by
        funext j
        by_cases hj : j = i <;> simp [z,hj,hi]
      have ht := ih hl z
      rw [he] at ht
      exact (fillOne_moves g i x y).append ht
  simpa [fill,sweep,sequential] using hh (Address.entries _) (Address.nodup _) u

end CoulombDynamics.Workspace.Borrow
