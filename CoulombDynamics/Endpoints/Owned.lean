module

public import CoulombDynamics.Execution.Limits
public import CoulombDynamics.Endpoints.Simulation
public import CoulombDynamics.Returns.Realized

/-!
# Owned execution of final and intermediate results
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics

open FinalTime Returns

open Model Execution Fermion

variable {n m g w d : ℕ} {G ε : ℝ} {P : Parameters} {b : Picture} {gaps : List ℝ}
    {l : Returns.Run n m g w} {S : (Config n m g → ℂ) → Prop}
    {A : Op n m g} {q : DataProgram n m g w}

/-- Apply the upfront bound in the final-time theorem to the native
algorithm on the whole owned data and work layout. -/
theorem FinalTime.Performs.owned (h : FinalTime.Performs S A ε G d q) :
    Native.Within (legal n m g (Fin w)) S A ε G q :=
  h.2.2.1.within h.1

/-- For every cut, one completion and its native realization. Even if
all the work of the schedule is charged to that prefix, the allowance
given by the original return theorem suffices. -/
theorem Returns.RunSpec.owned (h : Returns.RunSpec P b ε gaps G l) (i : ℕ) :
    let p := Returns.Timeline.word (l.take i)
    Native.Within (legal n m g (Fin w)) Alternating (target b P (gaps.take i).sum) ε G p := by
  have hs : l = l.take i ++ l.drop i := (List.take_append_drop _ _).symm
  have ht : Returns.Timeline.elapsed (l.take i) = (gaps.take i).sum := by
    rw [Returns.Timeline.elapsed,Returns.Timeline.gaps,List.map_take,← Returns.Timeline.gaps,h.1]
  have hh := h.2.2.2.2 _ _ hs
  rw [ht] at hh
  refine hh.within (le_trans ?_ h.2.1)
  have he := congrArg Returns.Timeline.word hs
  rw [Returns.Timeline.word_append] at he
  rw [he,List.length_append]
  exact_mod_cast Nat.le_add_right _ _

end CoulombDynamics
