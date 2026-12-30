module

public import CoulombDynamics.Returns.Periods
public import CoulombDynamics.Returns.Streaming.Encoded

/-!
# Reading the list of active words of an output cluster schedule
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

open CoulombDynamics.Uniform

variable {n m g w k r N c : ℕ} {a h : ℝ} {l : Run n m g (w+1)}
  {Y : DataProgram n m g w → Prop}

def group (h a : ℝ) (r : ℕ) (q : DataProgram n m g w) : Run n m g (w+1) :=
  ⟨h-r*a,reserve q ++ [tick n m g w]⟩ :: delays n m g w a r

theorem groups (hs : Series h a r Y k l) :
    ∃ f : Fin k → DataProgram n m g w,
      (∀ i, Y (f i)) ∧ l = (List.finRange k).flatMap (fun i => group h a r (f i)) := by
  induction hs with
  | nil => exact ⟨Fin.elim0,by intro i; exact Fin.elim0 i,rfl⟩
  | @cons k l q hq _ ih =>
    obtain ⟨f,hf,rfl⟩ := ih
    let g : Fin (k+1) → DataProgram n m _ w := Fin.cons q f
    refine ⟨g,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [g] using hq
      · simpa [g] using hf j
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    simp only [g,Fin.cons_zero,Fin.cons_succ,group,List.cons_append]

theorem tick_source {c : ℕ} (n m g w : ℕ) : Program.Printable c [tick n m g w] := by
  have hp : Code.Printable c
      ([.one (.inr (Fin.last w)) (phasePulse Real.pi)] : Code (Register n m g (w+1))) :=
    .cons (.sign _) .nil
  exact hp.compile

theorem all_sources {c : ℕ} (hs : Series h a r Y k l) (hy : ∀ q, Y q → Program.Printable c q) :
    ∀ z ∈ l, Program.Printable c z.gates := by
  induction hs with
  | nil => simp
  | cons hq _ ih =>
    intro z hz
    rw [List.mem_cons,List.mem_append] at hz
    rcases hz with rfl|hz|hz
    · exact ((hy _ hq).onWires _).append (tick_source _ _ _ _)
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hz
      exact tick_source _ _ _ _
    exact ih _ hz

end CoulombDynamics.Returns.Streaming
