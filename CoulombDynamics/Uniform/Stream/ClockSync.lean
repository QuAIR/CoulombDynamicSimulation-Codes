module

public import CoulombDynamics.Uniform.Stream.ClockResource

/-!
# Agreement at every output cut for one labelled board

Both interpretations use exactly the symbols returned by the board,
including the final marker of every interval. The finite sequence is
decoded from the actual packets produced by the register interpreter.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Board

open Execution Model Returns Returns.Streaming Stream.Cursor
open Rotation Rotation.Interpreter
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)
open FinalTime (operationBits operationError)

variable {n m g C L a : ℕ} {P : Parameters} {r : Overhead}
  (B : Board n m g C L a r) {β : Type} {δ ε : ℝ}
  {p : List (Packet C L a)} {l k : Run n m g (r L)} {gaps : List ℝ}
  {F : Body (W n m g L r)} {items : List (Item (L+7) a)}

def logical (receive : β → Option (Gate (W n m g L r)) → β) (u : β)
    (p : List (Packet C L a)) : β :=
  B.visit (fun v t => receive v (t.map interpret)) u p

def physical (b : ℕ) (receive : β → Option (Gate (W n m g L r)) → β) (u : β)
    (p : List (Packet C L a)) : β :=
  B.issue b (fun v t => receive v (t.map fun i => (Rotation.read i).gate)) u p

theorem logical_eq (receive : β → Option (Gate (W n m g L r)) → β) (u : β)
    (p : List (Packet C L a)) :
    B.logical receive u p =
      ((B.symbols p).map (Option.map interpret)).foldl receive u := by
  rw [logical,B.visit_eq,List.foldl_map]

theorem physical_eq (b : ℕ) (receive : β → Option (Gate (W n m g L r)) → β) (u : β)
    (p : List (Packet C L a)) :
    B.physical b receive u p =
      ((B.symbols p).map (Option.map (finiteGate b))).foldl receive u := by
  rw [physical,B.issue_eq,List.foldl_map,List.foldl_map]
  simp only [Option.map_map]
  rfl

def Agreement (P : Parameters) (ε : ℝ) (gaps : List ℝ) (p : List (Packet C L a))
    (l k : Run n m g (r L)) : Prop :=
  let b := operationBits (overhead r) L+1
  Trace.Matches P B.mode ε gaps (overhead r) (charge r) L (B.symbols p) l k ∧
  B.Priced P gaps p ∧
  ∀ (i : ℕ) {β : Type} (receive : β → Option (Gate (W n m g L r)) → β) (u : β),
    B.logical receive u (p.take i) = (marked (l.take i)).foldl receive u ∧
    B.physical b receive u (p.take i) = (marked (k.take i)).foldl receive u

theorem agreement (hn : 1 ≤ n)
    (f : DyadicSample (L+7) (physicalPrefactor P)) (hf : B.code = f.code)
    (he : p.map B.requestOf = requests F items)
    (hg : items.map Item.delay = gaps)
    (h : Ledger (r:=r) B.reference F P B.mode δ 0 0 items l)
    (hr : RunSpec P B.mode ε gaps (returnBound (overhead r L) n m gaps.length P gaps.sum) l)
    (hs : Reserved P B.mode ε (operationError (overhead r) L) (charge r L) l)
    (ht : Traffic P gaps.length gaps.sum (overhead r) (charge r) L l) :
    ∃ k, B.Agreement P ε gaps p l k := by
  have hw : B.reference.Ready 0 (p.map B.requestOf) (memory r L) := he.symm ▸ h.ready
  have hx : (B.symbols p).map (Option.map interpret) = marked l := by
    rw [B.symbols_eq f hf hw,he,h.markers]
  obtain ⟨k,hk⟩ := Trace.certify hs hr ht hx (B.admitted p)
  refine ⟨k,hk,B.priced hn gaps f hf he hg h,?_⟩
  intro i β receive u
  have hp : ∃ x, B.symbols p = B.symbols (p.take i) ++ x := by
    obtain ⟨x,hx⟩ := B.symbols_append (p.take i) (p.drop i)
    rw [List.take_append_drop] at hx
    exact ⟨x,hx⟩
  have hl := B.prefixes f hf he h i
  have hc := Trace.cut i hp hl hk.2.1 hk.2.2.2.2.2.2.2.1
  rw [B.logical_eq,B.physical_eq,hl,hc]
  exact ⟨rfl,rfl⟩

end CoulombDynamics.Uniform.Clock.Board
