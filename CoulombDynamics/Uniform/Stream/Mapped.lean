module

public import CoulombDynamics.Uniform.Stream.Traffic

/-!
# Pointwise encoding preserves every dispatch, including idle events
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Stream.Cursor

open Execution

variable {α β : Type}

def Dispatch.map (f : α → β) (x : Dispatch α) : Dispatch β :=
  ⟨x.out.map f,x.bank,x.nodes,x.probes,x.scans⟩

@[simp] theorem Dispatch.bank_map (f : α → β) (x : Dispatch α) : (x.map f).bank = x.bank := rfl

@[simp] theorem Dispatch.access_map (f : α → β) (x : Dispatch α) : (x.map f).access = x.access := rfl

theorem seek_map (f : α → β) (p : List α) (i a : ℕ) :
    seek (p.map f) i a = ((seek p i a).1.map f,(seek p i a).2) := by
  induction p generalizing i a with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ _

theorem burst_map (f : α → β) (p : List α) (i : ℕ) :
    burst (p.map f) i = (burst p i).map f := by
  simp [burst,seek_map,Dispatch.map]

theorem descend_map (f : α → β) (B i j : ℕ) (x : Dispatch α) :
    descend B i j (fun _ => x.map f) = (descend B i j (fun _ => x)).map f := by
  unfold descend
  split <;> rfl

theorem dispatch_map (B : ℕ) (f : α → β) (s : Stream α) (z : ℕ) :
    dispatch B (s.map f) z = (dispatch B s z).map f := by
  induction s generalizing z with
  | leaf p =>
    simp only [Stream.map,dispatch]
    split
    · rfl
    exact burst_map _ _ _
  | append s t hs ht =>
    simp only [Stream.map,dispatch,hs,ht]
    split_ifs <;> first | rfl | exact descend_map _ _ _ _ _
  | loop n g h =>
    simp only [Stream.map,dispatch,h]
    split_ifs <;> first | rfl | exact descend_map _ _ _ _ _

theorem reports_map (B : ℕ) (f : α → β) (s : Stream α) (k z : ℕ) :
    reports B (s.map f) k z = (reports B s k z).map (Dispatch.map f) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [reports,dispatch_map,Dispatch.bank_map]
    split
    · rfl
    rw [List.map_cons,ih]

end CoulombDynamics.Uniform.Stream.Cursor
