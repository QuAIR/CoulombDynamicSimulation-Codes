module

public import CoulombDynamics.Uniform.Stream.ClusterTags

/-!
# Feeding a finite renderer from a single recurring integer packet

A physical gate extends onto the new register unchanged. A delimiter
invokes the short counter for the terminal phase and for the later
outputs of this period. The outer counter needs only one gap request.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Board

open Execution Model Returns Returns.Streaming Stream.Cursor
open Rotation Rotation.Interpreter Cluster

variable {n m g C L d : ℕ} {r : Overhead} {β : Type} (B : Board n m g C L d r)

abbrev Extra (n m g L : ℕ) (r : Overhead) := Register n m g (r L+1)

def extended (R : ℕ) (p : List (Packet C L d)) : List (Option (Source (Extra n m g L r))) :=
  (((B.log 0 p).filterMap Dispatch.out).flatMap (convert R)).map (Option.map encodeTag)

def handle (R b : ℕ) (receive : β → Option (Entry (Extra n m g L r) b) → β) :
    β → Report n m g L r → β :=
  fun u v => push (forward R (fun x t =>
    receive x (t.map (fun j => Bank.render (charge r L) b (encodeTag j))))) u v.out

def periodic (R b : ℕ) (receive : β → Option (Entry (Extra n m g L r) b) → β)
    (u : β) (q : Packet C L d) (k : ℕ) :=
  ((fun v => B.next (handle R b receive) v q)^[k] (0,u)).2

theorem repeat_fold {α : Type} (f : β → α → β) (u : β) (q : α) (k : ℕ) :
    (fun v => f v q)^[k] u = (List.replicate k q).foldl f u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,List.replicate_succ,List.foldl_cons]
    exact ih _

theorem push_all {α : Type} (l : List (Dispatch α)) (f : β → α → β) (u : β) :
    l.foldl (fun x y => push f x y.out) u = (l.filterMap Dispatch.out).foldl f u := by
  induction l generalizing u with
  | nil => rfl
  | cons y l ih =>
    rw [List.foldl_cons,ih,List.filterMap_cons]
    cases y.out <;> rfl

theorem extended_admitted (R : ℕ) (p : List (Packet C L d)) :
    ∀ t ∈ B.extended R p, Allowed (charge r L) t := by
  intro t ht s hs
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp hs
  exact pack_admitted i

theorem periodic_eq (R b : ℕ) (receive : β → Option (Entry (Extra n m g L r) b) → β)
    (u : β) (q : Packet C L d) (k : ℕ) :
    B.periodic R b receive u q k =
      ((B.extended R (List.replicate k q)).map (Option.map (generate b))).foldl receive u := by
  rw [periodic,repeat_fold,B.fold]
  change (B.log 0 (List.replicate k q)).foldl (handle R b receive) u = _
  have he : (B.extended R (List.replicate k q)).map (Option.map (Bank.render (charge r L) b)) =
      (B.extended R (List.replicate k q)).map (Option.map (generate b)) := by
    apply List.map_congr_left
    rintro (_|s) hs
    · rfl
    exact congrArg some (Bank.generate_eq (B.extended_admitted R _ _ hs s rfl) b)
  unfold handle
  rw [← he,push_all,forward_eq,extended,List.foldl_map,List.foldl_map]
  simp only [Option.map_map]
  rfl

theorem extended_eq {p : List (Packet C L d)} {l : Run n m g (r L)}
    (a : ℝ) (R : ℕ) (h : (B.symbols p).map (Option.map interpret) = marked l) :
    (B.extended R p).map (Option.map interpret) = marked (expand a R l) := by
  have aux {W : Type} {c : ℕ} (t : List (Option (Tagged W c))) :
      (t.map (Option.map encodeTag)).map (Option.map interpret) = t.map (Option.map Tagged.gate) := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro (_|s) _
    · rfl
    exact congrArg some (interpret_pack s)
  rw [extended,aux]
  apply convert_eq
  rw [symbols,aux] at h
  exact h

theorem periodic_physical (R b : ℕ) (receive : β → Option (Gate (Extra n m g L r)) → β)
    (u : β) (q : Packet C L d) (k : ℕ) :
    B.periodic R b (fun v t => receive v (t.map fun j => (Rotation.read j).gate)) u q k =
      ((B.extended R (List.replicate k q)).map (Option.map (finiteGate b))).foldl receive u := by
  rw [B.periodic_eq,List.foldl_map,List.foldl_map]
  simp only [Option.map_map]
  rfl

end CoulombDynamics.Uniform.Clock.Board
