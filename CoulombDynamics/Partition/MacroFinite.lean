module

public import CoulombDynamics.Partition.MacroChoice

/-!
# Bounded control records for both directions of traversal

An address calculation is used only for the requested node. Every
reachable node admits the same three-record representation, even if
the current instruction belongs to a local, non-recursive segment.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Partition.Window.Driver

open Execution Macro ColorWord CoulombDynamics.Uniform
open scoped Classical

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {N Q P S H m g w d : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w) (u : Overhead)

def choice (d : ℕ) (j : Job) : Selector.Choice (wordBits u H) :=
  (C.selector d j).save (wordBits u H)

def restored (d : ℕ) (j : Job) := Selector.recover (C.choice u d j)

theorem choice_same (D : Driver leaf N Q P H m g w) :
    C.choice u = D.choice u := by
  funext d j
  rw [choice,choice,C.selector_same D]

theorem restored_eq {j : Job} (hs : S ≤ 2*N) (hd : d+1 ≤ H)
    (hj : C.Inside (d+1) (rangeLimit u H S w m g) j) :
    C.restored u d j = C.selector d j := by
  have hf := C.selector_fits u (f:=⟨d,⟨j,false,0⟩⟩) (k:=0) hs ⟨hd,hj,le_rfl⟩
  change (C.selector d j).All (Selector.Fits (wordBits u H)) at hf
  unfold restored choice
  unfold selector at hf ⊢
  rw [ite_eq_left (And.intro hj.1.positive hj.1.capacity)] at hf ⊢
  split
  · rfl
  rename_i hn
  rw [ite_eq_right hn] at hf
  apply Selector.recover_triple
  exact hf

theorem restored_path (hs : S ≤ 2*N) (B : ℕ) (hd : d ≤ H) (t : Ticket)
    (ht : C.Inside d (rangeLimit u H S w m g) t.job) :
    Selector.path (C.restored u) B d t = descendPath C.fixed B d t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [Selector.path,descendPath,C.restored_eq u hs hd ht,selector_eq,
      ← Selector.shape_turn,Selector.shape_next]
    cases h : ((C.fixed d t.job).orient t.rev).select B t.pc with
    | none => rfl
    | some x =>
      have hx := Macro.Plan.select_guard (C.fixed_inside hd ht t.rev) B t.pc x h
      exact congrArg (List.cons _) (ih (Nat.le_of_succ_le hd) _ hx.1)

def finitePath (S b B : ℕ) (rev : Bool) (k : ℕ) :=
  Selector.pack (C.restored u) B (wordBits u H+b) (treeDepth Q N) ⟨start S w m g,rev,k⟩

theorem finitePath_eq (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H)
    (b B : ℕ) (rev : Bool) (k : ℕ) :
    C.finitePath u S b B rev k =
      (descendPath C.fixed B (treeDepth Q N) ⟨start S w m g,rev,k⟩).map
        (Macro.compress (wordBits u H+b)) := by
  have hd := (treeDepth_le C.order_pos C.room.log).trans C.room.Qle
  rw [finitePath,Selector.pack_eq,C.restored_path u hs B hd _ (C.root_inside u hS hs hv)]

end CoulombDynamics.Partition.Window.Driver
