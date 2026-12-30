module

public import CoulombDynamics.Execution.Code

/-!
# Depth of the reverse instruction list

Compilation and reversal may give different gate representatives. Each
reversed instruction still occupies exactly its original support.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution

variable {W : Type} [DecidableEq W] {d : ℕ}

omit [DecidableEq W] in
theorem inverse_append (p q : Code W) :
    Code.inverse (p ++ q) = Code.inverse q ++ Code.inverse p := by simp [Code.inverse]

theorem support_inverse (p : Code W) :
    Program.support (Code.compile (Code.inverse p)) = Program.support (Code.compile p) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [show a :: p = [a] ++ p from rfl, inverse_append, Code.compile_append,
      Program.support_append, ih, Finset.union_comm, Code.compile_append, Program.support_append]
    cases a <;> rfl

omit [DecidableEq W] in
theorem split_compilation {q r : Program W} {p : Code W} (h : Code.compile p = q ++ r) :
    ∃ u v, p = u ++ v ∧ Code.compile u = q ∧ Code.compile v = r := by
  refine ⟨p.take q.length, p.drop q.length, (List.take_append_drop _ _).symm,?_,?_⟩
  · rw [Code.compile, List.map_take, ← Code.compile, h, List.take_left]
  rw [Code.compile, List.map_drop, ← Code.compile, h, List.drop_left]

theorem reverse_schedule {q : Program W} (h : RunsIn q d) {p : Code W}
    (he : Code.compile p = q) : RunsIn (Code.compile (Code.inverse p)) d := by
  induction h generalizing p with
  | empty =>
    have hh := congrArg List.length he
    simp at hh
    rw [hh]
    exact RunsIn.empty
  | single a =>
    apply (RunsIn.sequential _).weaken
    rw [Code.length_compile, Code.length_inverse, ← Code.length_compile p, he]
    exact le_rfl
  | serial hp hq ih jh =>
    obtain ⟨u,v,rfl,hu,hv⟩ := split_compilation he
    rw [inverse_append, Code.compile_append, Nat.add_comm]
    exact (jh hv).serial (ih hu)
  | parallel hp hq hd ih jh =>
    obtain ⟨u,v,rfl,hu,hv⟩ := split_compilation he
    rw [inverse_append, Code.compile_append, max_comm]
    exact (jh hv).parallel (ih hu) (by rw [support_inverse,support_inverse,hu,hv]; exact hd.symm)
  | weaken hp hd ih => exact (ih he).weaken hd

theorem reverse_depth {p : Code W} (h : RunsIn (Code.compile p) d) :
    RunsIn (Code.compile (Code.inverse p)) d := reverse_schedule h rfl

end CoulombDynamics.Workspace.Routing
