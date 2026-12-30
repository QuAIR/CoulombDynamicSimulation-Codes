module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Angles

/-!
# Parallel execution of a family on disjoint wires
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution

variable {α W U : Type} [DecidableEq W] [DecidableEq U]

theorem in_sequential_support {p : α → Code W} {l : List α} {j : W}
    (h : j ∈ Program.support (Code.compile (sequential p l))) :
    ∃ i ∈ l, j ∈ Program.support (Code.compile (p i)) := by
  induction l with
  | nil => simp [sequential] at h
  | cons a l ih =>
    rw [sequential, List.flatMap_cons, Code.compile_append, Program.support_append,
      Finset.mem_union] at h
    rcases h with h|h
    · exact ⟨a,List.mem_cons_self,h⟩
    obtain ⟨i,hi,hj⟩ := ih h
    exact ⟨i,List.mem_cons_of_mem a hi,hj⟩

theorem parallel_list (e : α → U ↪ W) (p : α → Code U) {d : ℕ}
    (hd : ∀ i, RunsIn (Code.compile (p i)) d)
    (he : ∀ i j, i ≠ j → Apart (e i) (e j)) (l : List α) (hl : l.Nodup) :
    RunsIn (Code.compile (sequential (fun i => Code.onWires (e i) (p i)) l)) d := by
  induction l with
  | nil => exact RunsIn.empty.weaken (Nat.zero_le _)
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    rw [sequential, List.flatMap_cons, Code.compile_append, Code.compile_onWires]
    have hp := (hd a).map (e a)
    have hq := ih hl
    rw [← max_self d]
    apply hp.parallel hq
    rw [Finset.disjoint_left, Program.support_onWires]
    intro j hj hs
    obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨i,hi,hj⟩ := in_sequential_support
      (p:=fun i => Code.onWires (e i) (p i)) (l:=l) hs
    rw [Code.compile_onWires, Program.support_onWires] at hj
    obtain ⟨t,_,ht⟩ := Finset.mem_map.mp hj
    exact he a i (by rintro rfl; contradiction) s t ht.symm

theorem parallel_sweep [Fintype α] [Address α] (e : α → U ↪ W) (p : α → Code U) {d : ℕ}
    (hd : ∀ i, RunsIn (Code.compile (p i)) d)
    (he : ∀ i j, i ≠ j → Apart (e i) (e j)) :
    RunsIn (Code.compile (sweep (fun i => Code.onWires (e i) (p i)))) d :=
  parallel_list e p hd he _ (Address.nodup _)

end CoulombDynamics.Workspace
