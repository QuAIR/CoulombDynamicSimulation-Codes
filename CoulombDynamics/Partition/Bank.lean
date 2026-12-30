module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Independent
public import CoulombDynamics.Workspace.Parallel

/-!
# One physical array of arbitrary gate lists on disjoint wires

The same list order is used in the scheduling and analytic proofs.
Empty slots are genuine calls on their disabled inputs.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Bank

open Execution Workspace
open scoped Classical Matrix.Norms.L2Operator

variable {I U W : Type} {d : ℕ}

def line (p : I → Program W) (l : List I) : Program W := l.flatMap p

def array [Fintype I] [Address I] (p : I → Program W) := line p (Address.entries _)

theorem line_length (p : I → Program W) (h : ∀ i, (p i).length ≤ d) (l : List I) :
    (line p l).length ≤ l.length*d := by
  induction l with
  | nil => simp [line]
  | cons i l ih =>
    rw [line,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h i)

theorem length [Fintype I] [Address I] (p : I → Program W) (h : ∀ i, (p i).length ≤ d) :
    (array p).length ≤ Fintype.card I*d := by simpa [array] using line_length p h (Address.entries _)

variable [DecidableEq W]

theorem support {p : I → Program W} {l : List I} {j : W}
    (h : j ∈ Program.support (line p l)) : ∃ i ∈ l, j ∈ Program.support (p i) := by
  induction l with
  | nil => simp [line] at h
  | cons a l ih =>
    rw [line,List.flatMap_cons,Program.support_append,Finset.mem_union] at h
    rcases h with h|h
    · exact ⟨a,List.mem_cons_self,h⟩
    obtain ⟨i,hi,hj⟩ := ih h
    exact ⟨i,List.mem_cons_of_mem _ hi,hj⟩

variable [DecidableEq U]

theorem line_depth (e : I → U ↪ W) (p : I → Program U) (hd : ∀ i, RunsIn (p i) d)
    (he : ∀ i j, i ≠ j → Apart (e i) (e j)) (l : List I) (hl : l.Nodup) :
    RunsIn (line (fun i => Program.onWires (e i) (p i)) l) d := by
  induction l with
  | nil => exact RunsIn.empty.weaken (Nat.zero_le _)
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [line,List.flatMap_cons,← max_self d]
    refine ((hd i).map _).parallel (ih hl) ?_
    rw [Finset.disjoint_left,Program.support_onWires]
    intro j hj hs
    obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨k,hk,hj⟩ := support (p := fun i => Program.onWires (e i) (p i)) (l := l) hs
    rw [Program.support_onWires] at hj
    obtain ⟨t,_,ht⟩ := Finset.mem_map.mp hj
    exact he i k (by rintro rfl; contradiction) s t ht.symm

theorem depth [Fintype I] [Address I] (e : I → U ↪ W) (p : I → Program U) (hd : ∀ i, RunsIn (p i) d)
    (he : ∀ i j, i ≠ j → Apart (e i) (e j)) :
    RunsIn (array (fun i => Program.onWires (e i) (p i))) d :=
  line_depth e p hd he _ (Address.nodup _)

end CoulombDynamics.Partition.Bank
