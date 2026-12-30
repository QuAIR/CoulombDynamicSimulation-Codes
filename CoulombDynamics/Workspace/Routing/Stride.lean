module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Sort
public import CoulombDynamics.Workspace.Routing.Wiring

/-!
# Fixed-stride traversal of comparison layers
-/

@[expose] public section

namespace CoulombDynamics.Workspace.Routing

open Execution Function.Embedding
set_option synthInstance.maxSize 2048

variable {D W U α β : Type} {d k j r : ℕ}

theorem remap_twice (e : D ↪ U) (f : U ↪ W) (p : Code D) :
    Code.onWires f (Code.onWires e p) = Code.onWires (e.trans f) p := by
  simp only [Code.onWires,List.map_map]
  apply List.map_congr_left
  rintro (a|a) _ <;> rfl

theorem stride (l : List α) (p : α → List β) (hp : ∀ x, (p x).length = d)
    (hj : j < l.length) (hr : r < d) :
    (l.flatMap p)[d*j+r]? = (p l[j])[r]? := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x l ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero => simp [List.getElem?_append_left (show r < (p x).length by rwa [hp])]
    | succ j =>
      rw [List.getElem?_append_right (by rw [hp,Nat.mul_succ]; omega),hp,Nat.mul_succ]
      rw [show d*j+d+r-d = d*j+r by omega,List.getElem_cons_succ]
      exact ih (by simpa using hj)

def historyAt (i : Fin d) : (D ⊕ U) ↪ History D U d :=
  sumMap (Function.Embedding.refl _) ⟨fun u => (i,u),by intro _ _ h; exact congrArg Prod.snd h⟩

theorem history_next (i : Fin d) :
    (historyAt (D:=D) (U:=U) i).trans later = historyAt i.succ := by
  ext a
  cases a <;> rfl

variable (w : ℕ) (I : Type) [Fintype I] [Address I]

theorem unroll (l : List (Layer k)) :
    run w I l = (List.finRange l.length).flatMap fun j =>
      Code.onWires (historyAt j) (stage w I (l.get j)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [run,ih]
    simp only [List.length_cons,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
      List.get_cons_zero,List.get_cons_succ']
    congr 1
    unfold Code.onWires
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro j _
    rw [← Code.onWires,← Code.onWires,← Code.onWires,remap_twice,history_next]

theorem stage_exact (e : Layer k) :
    (stage w I e).length = (switching w I).length * 2^k := by
  simp [stage,across,length_sweep,Index,mul_comm]

theorem run_exact (l : List (Layer k)) :
    (run w I l).length = (switching w I).length * 2^k * l.length := by
  induction l with
  | nil => simp [run]
  | cons e l ih =>
    rw [run,List.length_append,Code.length_onWires,Code.length_onWires,stage_exact,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem run_get (l : List (Layer k)) (j : Fin l.length)
    (hr : r < (switching w I).length*2^k) :
    (run w I l)[(switching w I).length*2^k*j.val+r]? =
     (stage w I (l.get j))[r]?.map (Instruction.map (historyAt j)) := by
  rw [unroll,stride _ _ (fun a => (Code.length_onWires _ _).trans (stage_exact _ _ _))
    (by simp) hr,List.getElem_finRange,Code.onWires,List.getElem?_map]
  rfl

end CoulombDynamics.Workspace.Routing
