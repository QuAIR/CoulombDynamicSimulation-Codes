module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.NameEntries
public import CoulombDynamics.Partition.BankEntries
public import CoulombDynamics.Partition.ExactColumns

/-!
# A physical signal cell at each possible group head

One additional control wire is set precisely at the large group heads.
It stays live through all three child calls.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ControlWord

open Execution Matrix
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 430000

abbrev Cell (S : Type) [Fintype S] [Address S] (K : ℕ) := SignalPlan.Bank Empty S K ⊕ Unit

def vacant : Unit ↪ Bits Empty := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim ..⟩

variable {S : Type} {K : ℕ} [Fintype S] [Address S] [DecidableEq S]

def atHead (a : Name S K) : Bits (Cell S K) :=
  Sum.elim (SignalPlan.cleanJoint vacant S K (pair () a)) (fun _ => 1)

def initial (S : Type) [Fintype S] [Address S] (K : ℕ) : Bits (Cell S K) :=
  Sum.elim 0 (fun _ => 1)

def sense (S : Type) [Fintype S] [Address S] (K : ℕ) : Bus S K ↪ Cell S K :=
  (SignalPlan.scope Empty S K).trans (Function.Embedding.inl.trans Function.Embedding.inl)

omit [DecidableEq S] in
theorem sense_head (a : Name S K) : atHead a ∘ sense S K = key S K a := by
  funext i
  rcases i with (((s|j)|u)|v) <;> rfl

omit [DecidableEq S] in
theorem atHead_injective : Function.Injective (atHead (S := S) (K := K)) := by
  intro a b h
  apply (key S K).injective
  rw [← sense_head,← sense_head,h]

omit [DecidableEq S] in
theorem initial_eq : initial S K =
    Sum.elim (SignalPlan.cleanBlank vacant S K ()) (fun _ => 1) := by
  funext i
  rcases i with (((((x|s)|j)|u)|v)|q)|r
  · exact Empty.elim x
  all_goals rfl

def switch {W : Type} (c : Code W) := Code.compile (Code.control 1 c)

theorem switch_high {W : Type} [Fintype W] [DecidableEq W] (c : Code W) (x y : Bits W) :
    Program.eval (switch c) (Sum.elim x (fun _ => 1)) (Sum.elim y (fun _ => 1)) =
      Code.eval c x y := by
  change Code.eval (Code.control 1 c) _ _ = _
  rw [Code.eval_control,Execution.controlled_active 1 _ (Sum.elim x (fun _ => 1)) _ rfl,place_left,tensor_apply]
  change Code.eval c x y * (1 : Operator Unit) (fun _ => 1) (fun _ => 1) = _
  rw [Matrix.one_apply_eq,mul_one]

theorem switch_low {W : Type} [Fintype W] [DecidableEq W] (c : Code W) :
    Program.eval (switch c) 0 0 = 1 := by
  change Code.eval (Code.control 1 c) _ _ = _
  rw [Code.eval_control,Execution.controlled_idle _ _ _ _ (show (0:Bit) ≠ 1 by decide),Matrix.one_apply_eq]

variable (L : SignalPlan K)

theorem start_entry (a : Name S K) (upper : Bool) :
    Program.eval (switch (L.start Empty S upper)) (atHead a) (initial S K) =
      amp L upper a := by
  rw [atHead,initial_eq,switch_high]
  exact (entry_of_columns _ _ _ _ (L.start_eval (S := S) vacant upper) (pair () a) ()).trans
    (unit_entry L upper a)

theorem reflect_entry (a b : Name S K) (upper minus : Bool) :
    Program.eval (switch (L.reflect Empty S upper minus)) (atHead a) (atHead b) =
      turn L S upper minus a b := by
  rw [atHead,atHead,switch_high,entry_of_columns _ _ _ _ (L.reflect_eval (S := S) vacant upper minus),
    turn_entry,Matrix.one_apply_eq,mul_one]

end CoulombDynamics.Partition.ControlWord
