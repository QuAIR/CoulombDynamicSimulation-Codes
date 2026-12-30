module

public import CoulombDynamics.Returns.Streaming.Pieces

/-!
# Streaming a timeline with an explicit delimiter at each cut
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

variable {n m g w a c : ℕ} {P : Parameters} {W : Type}

def marked (l : Timeline W) : List (Option (Gate W)) :=
  l.flatMap fun z => z.gates.map some ++ [none]

@[simp] theorem marked_append (l k : Timeline W) :
    marked (l++k) = marked l ++ marked k := List.flatMap_append

theorem erase_marks (l : Timeline W) : (marked l).filterMap id = l.word := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change (z.gates.map some ++ [none] ++ marked l).filterMap id = _
    rw [List.filterMap_append,ih]
    simp [Timeline.word_cons,List.filterMap_map]

theorem length_marked (l : Timeline W) : (marked l).length = l.word.length+l.length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change (z.gates.map some ++ [none] ++ marked l).length = _
    simp only [List.length_append,List.length_map,Timeline.word_cons,List.length_cons,List.length_nil,ih]
    omega

def chargeOf (a n m : ℕ) (P : Parameters) (z : Segment W) :=
  volume n (gateBound a n m P z.gap)

theorem charge_le (l : Timeline W)
    (h : ∀ z ∈ l, (z.gates.length:ℝ) ≤ gateBound a n m P z.gap) :
    ((l.map (chargeOf a n m P)).sum:ℝ) ≤
      ↑(l.length*n) + returnBound a n m l.length P l.elapsed := by
  induction l with
  | nil => simp [returnBound]
  | cons z l ih =>
    have hh := h z List.mem_cons_self
    have ha := Nat.floor_le ((Nat.cast_nonneg _).trans hh)
    specialize ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons,List.sum_cons,Nat.cast_add,chargeOf,volume,Nat.cast_add,
      List.length_cons,Timeline.elapsed_cons,returnBound_add,Nat.succ_mul l.length n,Nat.cast_add]
    linarith

theorem charge_sum (l : Run n m g w)
    (h : ∀ z ∈ l, (z.gates.length:ℝ) ≤ gateBound a n m P z.gap) :
    ∑ i : Fin l.length, chargeOf a n m P (l.get i) ≤
      volume (l.length*n) (returnBound a n m l.length P l.elapsed) := by
  have he := charge_le l h
  rw [← List.sum_ofFn]
  change (List.ofFn (chargeOf a n m P ∘ l.get)).sum ≤ _
  rw [← List.map_ofFn,List.ofFn_get,volume,Nat.add_comm (l.length*n)]
  apply Nat.sub_le_iff_le_add.mp
  apply Nat.le_floor
  have hh := Steps.cost h
  have h₀ := (Nat.cast_nonneg _).trans hh
  by_cases h' : l.length*n ≤ (l.map (chargeOf a n m P)).sum
  · rw [Nat.cast_sub h']
    linarith
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
  exact h₀

def sequence {α : Type} (l : Timeline W) (f : Segment W → List α) (u : Segment W → ℕ)
    (h : ∀ z ∈ l, Nonempty (Uniform.Walk (u z) c c (f z)))
    {b : ℕ} (hl : l.length ≤ b) (hu : ∑ i : Fin l.length, u (l.get i) ≤ b) :
    Uniform.Walk b (2*c+1) (2*c+1) (l.flatMap f) := by
  let x (i : Fin l.length) := (h (l.get i) (List.get_mem l i)).some
  refine ((Uniform.Walk.variableRows (u:=fun i : Fin l.length => u (l.get i))
    (f:=fun i : Fin l.length => f (l.get i)) x hl
    (k:=1) (by simpa using hu)).mono le_rfl le_rfl (by omega)).cast ?_
  rw [← List.flatMap_map l.get f,List.map_get_finRange]

def addMarker {l c : ℕ} {p : Program W} (x : Uniform.Walk l c c p) :
    Uniform.Walk l (c+3) (c+3) (p.map some ++ [none]) :=
  ((x.map some).append (Uniform.Walk.leaf l (le_refl 1))).mono le_rfl le_rfl (by omega)

end CoulombDynamics.Returns.Streaming
