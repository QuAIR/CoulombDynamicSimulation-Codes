module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Segment

/-!
# Exact prefix values on dynamically delimited intervals
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Segment

open Workspace Workspace.Network Workspace.Routing Execution

variable {A B : Type} {n a t w : ℕ}

theorem next {f : B → B → B} (hf : ∀ x y z, f (f x y) z = f x (f y z))
    (x : Fin n → B) (h : a+1 < n) :
    inclusive f x ⟨a+1,h⟩ = f (inclusive f x ⟨a,by omega⟩) (x ⟨a+1,h⟩) := by
  cases n with
  | zero => omega
  | succ n => exact inclusive_succ hf x ⟨a,by omega⟩

theorem at_head {f : Bits A → Bits A → Bits A} (hf : ∀ x y z, f (f x y) z = f x (f y z))
    (x : Fin n → Bits (Marked A)) (h : a < n) (hm : a = 0 ∨ mark (x ⟨a,h⟩) = 1) :
    inclusive (combine f) x ⟨a,h⟩ = x ⟨a,h⟩ := by
  cases a with
  | zero => cases n <;> first | omega | rfl
  | succ a =>
    rw [next (associative hf) x h, combine, ite_eq_left (hm.resolve_left (by omega))]

/-- Only the marks and values *inside* the interval are constrained. -/
theorem scan {f : Bits A → Bits A → Bits A} (hf : ∀ x y z, f (f x y) z = f x (f y z))
    (x : Fin n → Bits (Marked A)) (ht : a+t < n)
    (hm : a = 0 ∨ mark (x ⟨a,by omega⟩) = 1)
    (hs : ∀ i, i < t → ∀ h : a+i+1 < n, mark (x ⟨a+i+1,h⟩) ≠ 1)
    (Y : ℕ → Bits A) (h₀ : Y 0 = field (x ⟨a,by omega⟩))
    (h₁ : ∀ i, i < t → ∀ h : a+i+1 < n, Y (i+1) = f (Y i) (field (x ⟨a+i+1,h⟩))) :
    field (inclusive (combine f) x ⟨a+t,ht⟩) = Y t := by
  induction t with
  | zero =>
    change field (inclusive (combine f) x ⟨a,ht⟩) = _
    rw [at_head hf _ _ hm, h₀]
  | succ t ih =>
    have hh : a+t < n := by omega
    change field (inclusive (combine f) x ⟨a+t+1,ht⟩) = _
    rw [next (a := a+t) (associative hf) x ht, combine, ite_eq_right (hs t (by omega) ht),
      field_item, h₁ t (by omega) ht, ih hh hm (fun i hi => hs i (by omega)) h₀
        (fun i hi => h₁ i (by omega))]

theorem distribute [Fintype A] [Address A] [DecidableEq A] (x : Fin n → Bits (Marked A))
    (ht : a+t < n) (hm : a = 0 ∨ mark (x ⟨a,by omega⟩) = 1)
    (hs : ∀ i, i < t → ∀ h : a+i+1 < n, mark (x ⟨a+i+1,h⟩) ≠ 1) :
    field (inclusive (joint (operation (copy A))) x ⟨a+t,ht⟩) = field (x ⟨a,by omega⟩) := by
  rw [joint_operation]
  exact scan copy_assoc x ht hm hs (fun _ => field (x ⟨a,by omega⟩)) rfl (fun _ _ _ => rfl)

theorem add_digits (a b : ℕ) :
    joint (add w) (digits w a) (digits w b) = digits w (a+b) := by
  apply value_injective
  rw [joint, value_add, value_digits, value_digits, value_digits, ← Nat.add_mod]

theorem count (x : Fin n → Bits (Marked (Fin w))) (ht : a+t < n)
    (hm : a = 0 ∨ mark (x ⟨a,by omega⟩) = 1)
    (hs : ∀ i, i < t → ∀ h : a+i+1 < n, mark (x ⟨a+i+1,h⟩) ≠ 1)
    (y : ℕ → ℕ) (hy : ∀ i, i ≤ t → ∀ h : a+i < n, field (x ⟨a+i,h⟩) = digits w (y i)) :
    field (inclusive (joint (operation (add w))) x ⟨a+t,ht⟩) =
      digits w (∑ i ∈ Finset.range (t+1), y i) := by
  rw [joint_operation]
  refine scan add_assoc x ht hm hs
    (fun i => digits w (∑ j ∈ Finset.range (i+1), y j)) ?_ ?_
  · simpa using (hy 0 (by omega) (by omega)).symm
  · intro i hi h
    have he : field (x ⟨a+i+1,h⟩) = digits w (y (i+1)) := hy (i+1) hi h
    rw [he, add_digits, Finset.sum_range_succ]

end CoulombDynamics.Partition.Segment
