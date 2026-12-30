module

public import CoulombDynamics.Uniform.Stream.ClockBoard

/-!
# Online traversal of the labelled requests

A call consumes one signed packet, pumps its own port up to the
common limit, and returns the new integer carry. The journal is
a specification of the callback sequence, never a stored input.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Board

open Execution Model Workspace Returns Returns.Streaming Stream.Cursor
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)

variable {n m g C L a : ℕ} {P : Parameters} {r : Overhead}
  (B : Board n m g C L a r) {β : Type}

def next (receive : β → Report n m g L r → β) (x : ℕ × β) (q : Packet C L a) : ℕ × β :=
  let D := B.reference
  let update := (B.port x.1 q).relay (Walk.radix D.cap D.rate) receive
    (Walk.fuel D.cap D.rate) x.2
  (B.clock x.1 q .prev,update.1)

def feed (receive : β → Report n m g L r → β) (u : β) (p : List (Packet C L a)) : β :=
  (p.foldl (B.next receive) (0,u)).2

def log : ℕ → List (Packet C L a) → List (Report n m g L r)
  | _, [] => []
  | z, q::t => events B.reference.cap B.reference.rate (B.row z q) ++ log (B.clock z q .prev) t

theorem fold (receive : β → Report n m g L r → β) (u : β) (z : ℕ) (p : List (Packet C L a)) :
    p.foldl (B.next receive) (z,u) =
      (B.reference.carry z (p.map B.requestOf),(B.log z p).foldl receive u) := by
  induction p generalizing u z with
  | nil => rfl
  | cons q t ih =>
    simp only [List.foldl_cons,next,Stream.Port.relay,Stream.Port.read_eq,
      Stream.Port.pump_eq,serve_eq,log,List.foldl_append]
    exact ih _ _

theorem feed_eq (receive : β → Report n m g L r → β) (u : β) (p : List (Packet C L a)) :
    B.feed receive u p = (B.log 0 p).foldl receive u := by rw [feed,B.fold]

theorem resume (receive : β → Report n m g L r → β) (u : β) (p t : List (Packet C L a)) :
    B.feed receive u (p++t) =
      (t.foldl (B.next receive) (B.reference.carry 0 (p.map B.requestOf),B.feed receive u p)).2 := by
  rw [feed,List.foldl_append,B.fold receive u 0 p,B.feed_eq]

theorem log_append (z : ℕ) (p t : List (Packet C L a)) :
    B.log z (p++t) =
      B.log z p ++ B.log (B.reference.carry z (p.map B.requestOf)) t := by
  induction p generalizing z with
  | nil => rfl
  | cons q p ih =>
    rw [List.cons_append,log,log,ih,List.append_assoc]
    rfl

theorem ready_step {p : List (Packet C L a)} {q : Packet C L a} {z bits : ℕ}
    (h : B.reference.Ready z ((q::p).map B.requestOf) bits) :
    z ≤ 2^clockWidth L (L+7) a ∧ (B.requestOf q).1 ≤ 2^clockWidth L (L+7) a ∧
      B.reference.Ready (B.clock z q .prev) (p.map B.requestOf) bits := by
  have hh := h [] (B.requestOf q) (p.map B.requestOf) rfl
  refine ⟨hh.1,hh.2.1,?_⟩
  intro u x t hx
  exact h (B.requestOf q::u) x t (by rw [List.map_cons,hx]; rfl)

theorem log_eq {p : List (Packet C L a)} {z bits : ℕ}
    (f : DyadicSample (L+7) (physicalPrefactor P)) (hf : B.code = f.code)
    (h : B.reference.Ready z (p.map B.requestOf) bits) :
    (B.log z p).map (Dispatch.map (Option.map Tagged.gate)) =
      B.reference.journal z (p.map B.requestOf) := by
  induction p generalizing z with
  | nil => rfl
  | cons q p ih =>
    obtain ⟨hz,hy,hp⟩ := B.ready_step h
    rw [log,List.map_append,ih hp,List.map_cons,Reader.journal,events,← reports_map,
      B.row_eq f hf hz hy]
    rfl

theorem ready_take {p : List (Packet C L a)} {z bits : ℕ}
    (h : B.reference.Ready z (p.map B.requestOf) bits) (i : ℕ) :
    B.reference.Ready z ((p.take i).map B.requestOf) bits := by
  intro u q t he
  exact h u q (t ++ (p.drop i).map B.requestOf) (by
    have h₁ := congrArg (List.map B.requestOf) (List.take_append_drop i p).symm
    rw [List.map_append,he,List.append_assoc] at h₁
    exact h₁)

theorem log_cost {p : List (Packet C L a)} {z bits : ℕ}
    (f : DyadicSample (L+7) (physicalPrefactor P)) (hf : B.code = f.code)
    (h : B.reference.Ready z (p.map B.requestOf) bits) :
    cost (B.log z p) = cost (B.reference.journal z (p.map B.requestOf)) := by
  rw [← B.log_eq f hf h]
  simp only [cost,List.length_map,List.map_map]
  rfl

end CoulombDynamics.Uniform.Clock.Board
