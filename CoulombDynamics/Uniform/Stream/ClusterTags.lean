module

public import CoulombDynamics.Uniform.Stream.ClusterSeries

/-!
# Supplying the additional phase tags at cluster boundaries

The renderer needs only the repetition count. Neither the real period
nor the short delay is required for the word transformation.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Cluster

open Execution Model Returns Returns.Streaming
open Rotation

variable {n m g w c r : ℕ} {h a : ℝ} {l : Run n m g w} {β : Type}

abbrev Tag (n m g w c : ℕ) := Tagged (Register n m g w) c

def phase (n m g w c : ℕ) : Tag n m g (w+1) c :=
  ⟨.one (.inr (Fin.last w)) (phasePulse Real.pi),Pulse.Label.sign c⟩

def extend (x : Tag n m g w c) : Tag n m g (w+1) c :=
  x.map (moreWork n (RecordWires m g) (Fin.castSuccEmb : Fin w ↪ Fin (w+1)))

def marks {α : Type} (x : α) : ℕ → List (Option α)
  | 0 => []
  | k+1 => some x :: none :: marks x k

def convert (r : ℕ) : Option (Tag n m g w c) → List (Option (Tag n m g (w+1) c))
  | some x => [some (extend x)]
  | none => marks (phase n m g w c) (r+1)

def forward (r : ℕ) (receive : β → Option (Tag n m g (w+1) c) → β)
    (u : β) : Option (Tag n m g w c) → β
  | some x => receive u (some (extend x))
  | none => (fun v => receive (receive v (some (phase n m g w c))) none)^[r+1] u

theorem marks_fold {α : Type} (x : α) (k : ℕ) (receive : β → Option α → β) (u : β) :
    (marks x k).foldl receive u = (fun v => receive (receive v (some x)) none)^[k] u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [marks,List.foldl_cons,List.foldl_cons,ih,Function.iterate_succ_apply]

theorem forward_eq (r : ℕ) (receive : β → Option (Tag n m g (w+1) c) → β)
    (u : β) (t : List (Option (Tag n m g w c))) :
    t.foldl (forward r receive) u = (t.flatMap (convert r)).foldl receive u := by
  induction t generalizing u with
  | nil => rfl
  | cons y t ih =>
    rw [List.foldl_cons,ih,List.flatMap_cons,List.foldl_append]
    cases y with
    | none => rw [convert,marks_fold]; rfl
    | some y => rfl

theorem marks_map {α γ : Type} (f : α → γ) (x : α) (k : ℕ) :
    (marks x k).map (Option.map f) = marks (f x) k := by
  induction k <;> simp [marks, *]

theorem delays_eq (a : ℝ) (r : ℕ) :
    marked (delays n m g w a r) = marks (Returns.tick n m g w) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [delays,List.replicate_succ,marked_cons]
    rw [delays] at ih
    rw [ih]
    rfl

def reserveStep (r : ℕ) : Option (Gate (Register n m g w)) →
    List (Option (Gate (Register n m g (w+1))))
  | some x => [some (x.map (moreWork n (RecordWires m g) (Fin.castSuccEmb : Fin w ↪ Fin (w+1))))]
  | none => marks (Returns.tick n m g w) (r+1)

theorem step_eq (r : ℕ) (x : Option (Tag n m g w c)) :
    (convert r x).map (Option.map Tagged.gate) = reserveStep r (x.map Tagged.gate) := by
  cases x with
  | none => rw [convert,marks_map]; rfl
  | some y => simp only [convert,List.map_cons,Option.map_some,extend,Tagged.gate_map]; rfl

theorem lift_word (r : ℕ) (p : DataProgram n m g w) :
    (p.map some).flatMap (reserveStep r) = (reserve p).map some := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    rw [List.map_cons,List.flatMap_cons,ih]
    rfl

theorem reserve_eq (a : ℝ) (r : ℕ) (l : Run n m g w) :
    (marked l).flatMap (reserveStep r) = marked (expand a r l) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [marked_cons,List.flatMap_append,lift_word,List.flatMap_cons,ih,
      expand_cons,marked_cons,marked_append,delays_eq,List.map_append,List.append_assoc]
    rfl

theorem convert_eq (a : ℝ) (r : ℕ) {t : List (Option (Tag n m g w c))}
    (ht : t.map (Option.map Tagged.gate) = marked l) :
    (t.flatMap (convert r)).map (Option.map Tagged.gate) = marked (expand a r l) := by
  rw [← reserve_eq,← ht,List.flatMap_map,List.map_flatMap]
  exact List.flatMap_congr (fun y _ => step_eq r y)

end CoulombDynamics.Uniform.Clock.Cluster
