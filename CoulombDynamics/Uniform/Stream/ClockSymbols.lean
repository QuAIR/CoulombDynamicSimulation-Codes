module

public import CoulombDynamics.Uniform.Stream.ClockRelay

/-!
# Direct callbacks for idle events, interval delimiters and gate words

The source list is used only for the statement of correctness. The
consumer for a finite word executes a pair of postorder programs on
each fetched label and does not store a second copy of the circuit.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Board

open Execution Model Returns Returns.Streaming Stream.Cursor
open Rotation Rotation.Interpreter
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)

variable {n m g C L a : ℕ} {P : Parameters} {r : Overhead}
  (B : Board n m g C L a r) {α β : Type}

def symbols (p : List (Packet C L a)) : List (Option (Source (W n m g L r))) :=
  ((B.log 0 p).filterMap Dispatch.out).map (Option.map encodeTag)

def visit (receive : β → Option (Source (W n m g L r)) → β) (u : β)
    (p : List (Packet C L a)) : β :=
  B.feed (fun v e => push (fun b t => receive b (t.map encodeTag)) v e.out) u p

def issue (b : ℕ) (receive : β → Option (Entry (W n m g L r) b) → β)
    (u : β) (p : List (Packet C L a)) : β :=
  B.visit (fun v t => receive v (t.map (Bank.render (charge r L) b))) u p

theorem visit_eq (receive : β → Option (Source (W n m g L r)) → β) (u : β)
    (p : List (Packet C L a)) :
    B.visit receive u p = (B.symbols p).foldl receive u := by
  rw [visit,B.feed_eq,symbols,List.foldl_map]
  generalize B.log 0 p = l
  induction l generalizing u with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons,ih,List.filterMap_cons]
    cases e.out <;> rfl

theorem admitted (p : List (Packet C L a)) :
    ∀ t ∈ B.symbols p, ∀ s, t = some s → Admitted (charge r L) s := by
  intro t ht s hs
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp hs
  exact pack_admitted i

theorem issue_eq (b : ℕ) (receive : β → Option (Entry (W n m g L r) b) → β)
    (u : β) (p : List (Packet C L a)) :
    B.issue b receive u p =
      ((B.symbols p).map (Option.map (generate b))).foldl receive u := by
  have he : (B.symbols p).map (Option.map (Bank.render (charge r L) b)) =
      (B.symbols p).map (Option.map (generate b)) := by
    apply List.map_congr_left
    rintro (_|s) hs
    · rfl
    exact congrArg some (Bank.generate_eq (B.admitted p _ hs s rfl) b)
  rw [issue,B.visit_eq,← he,List.foldl_map]

theorem symbols_append (p t : List (Packet C L a)) :
    ∃ x, B.symbols (p++t) = B.symbols p ++ x := by
  simp only [symbols,B.log_append,List.filterMap_append,List.map_append]
  exact ⟨_,rfl⟩

theorem decode_log {W : Type} {c : ℕ} (l : List (Dispatch (Option (Tagged W c)))) :
    (((l.filterMap Dispatch.out).map (Option.map encodeTag)).map (Option.map interpret)) =
      (l.map (Dispatch.map (Option.map Tagged.gate))).filterMap Dispatch.out := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.filterMap_cons,List.map_cons,List.filterMap_cons]
    simp only [Dispatch.map]
    rcases h : e.out with _|_|x <;> simp [ih]

theorem symbols_eq {p : List (Packet C L a)} {bits : ℕ}
    (f : DyadicSample (L+7) (physicalPrefactor P)) (hf : B.code = f.code)
    (h : B.reference.Ready 0 (p.map B.requestOf) bits) :
    (B.symbols p).map (Option.map interpret) =
      (B.reference.journal 0 (p.map B.requestOf)).filterMap Dispatch.out := by
  rw [symbols,decode_log,B.log_eq f hf h]

theorem requests_eq (s : ∀ t : ℝ, Supply P t) (gaps : List ℝ)
    (pos : ∀ h ∈ gaps, 0 < h) (ht : gaps.sum ≤ (2:ℝ)^L) :
    (packets C a s gaps pos ht).map B.requestOf =
      requests (consult B.provider.base s) (schedule L a gaps pos s) := by
  change (packets C a s gaps pos ht).map
    (requestAt B.provider.base ∘ Packet.decode B.size) = _
  rw [← List.map_map,packets_eq,List.map_map,requests_schedule]
  apply List.map_congr_left
  intro t ht'
  exact (ask_eq B.provider.base a s (pos t ht').le
    ((time_le_sum gaps pos ht').trans ht)).symm

end CoulombDynamics.Uniform.Clock.Board
