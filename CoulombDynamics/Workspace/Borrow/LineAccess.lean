module

public import CoulombDynamics.Workspace.Borrow.LineOrder
public import CoulombDynamics.Uniform.Stream.Traffic

/-!
# Relabeling the actual output of the canonical generator

An idle dispatch reads no line labels. A gate is transformed just before
delivery to the consumer. Its width is at most two, independently of
the branch of the generating circuit.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Listing

open Execution Model CoulombDynamics.FinalTime
open CoulombDynamics.Uniform.Machine CoulombDynamics.Uniform.Walk

variable {n m g k d w l r b : ℕ} {D A β : Type}
    {e : Pairing n k} {P : Parameters} {T ε G : ℝ}

namespace LineOrder

variable (x : LineOrder e) (hn : n ≤ 2^b)

def ports (a : Gate (Wires n D A)) : Fin a.token.width ↪ Wires n D A where
  toFun i := translateWire (pairing_bound e) hn x.labels (a.wires i)
  inj' := by
    intro i j h
    have he := (translate (pairing_bound e) hn x.labels a).1
    exact (mapGate k x.labels a).wires.injective ((he i).trans (h.trans (he j).symm))

def changeGate (a : Gate (Wires n D A)) : Gate (Wires n D A) :=
  ⟨a.token,x.ports hn a⟩

theorem change_eq (a : Gate (Wires n D A)) : x.changeGate hn a = mapGate k x.labels a := by
  have h : x.ports hn a = (mapGate k x.labels a).wires :=
    Function.Embedding.ext (fun i => ((translate (pairing_bound e) hn x.labels a).1 i).symm)
  rw [changeGate,h]
  rfl

def forward (consume : β → Gate (Wires n D A) → β) (u : β) (a : Gate (Wires n D A)) :=
  consume u (x.changeGate hn a)

theorem dispatch {p : Program (Wires n D A)} (y : Uniform.Walk l r r p)
    (consume : β → Gate (Wires n D A) → β) (u : β) :
    y.feed (x.forward hn consume) (fuel l r) u =
      ((mapProgram k x.labels p).foldl consume u,0) := by
  rw [feed_eq,mapProgram,List.foldl_map]
  have he : x.forward hn consume = (fun u a => consume u (mapGate k x.labels a)) := by
    funext v a
    rw [forward,x.change_eq hn]
  rw [he]

end LineOrder

def portTime (a : Gate (Wires n D A)) :=
  a.token.width * (instructions Turn.code 1 + 1)

def portSpace (b : ℕ) := storage Turn.code b + 2*(b+1)

theorem time_per_gate (a : Gate (Wires n D A)) :
    portTime a ≤ 2*(factor Turn.code+1) := by
  have h : a.token.width ≤ 2 := by have := a.token.legal; omega
  exact Nat.mul_le_mul h (Nat.add_le_add_right (by simpa using (costs Turn.code 1 0).1) _)

theorem time_total (p : Program (Wires n D A)) :
    (p.map portTime).sum ≤ p.length * (2*(factor Turn.code+1)) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (time_per_gate _)

theorem space_per_gate (b : ℕ) : portSpace b ≤ (factor Turn.code+2)*(b+1) := by
  rw [portSpace,Nat.add_mul]
  exact Nat.add_le_add_right (costs Turn.code 1 b).2 _

theorem arbitrary_input (hk : 2*k ≤ n) (hn : n ≤ 2^b)
    (h : Scheduled (Paired (donors n k hk)) (lab P T : Op n m g) ε w G d l r) :
    ∃ p : DataProgram n m g w, ∃ y : Uniform.Walk l r r p, (p.length:ℝ) ≤ G ∧
      (p.map portTime).sum ≤ p.length * (2*(factor Turn.code+1)) ∧
      portSpace b ≤ (factor Turn.code+2)*(b+1) ∧
      ∀ e : Pairing n k, Nonempty (LineOrder e) ∧ ∀ x : LineOrder e,
        let q := mapProgram k x.labels p
        Clean (legal n m g _) (Paired e) q (lab P T) ε ∧
        Program.Printable r q ∧ q.length = p.length ∧ RunsIn q d ∧
        ∀ {β : Type} (consume : β → Gate (Wires n (RecordWires m g) (Fin w)) → β) (u : β),
          y.feed (x.forward hn consume) (fuel l r) u = (q.foldl consume u,0) := by
  obtain ⟨p,hg,_,⟨y⟩,hp⟩ := scheduled_uniform hk h
  refine ⟨p,y,hg,time_total p,space_per_gate b,?_⟩
  intro e
  refine ⟨LineOrder.cover e,?_⟩
  intro x
  obtain ⟨hc,hl,hd,hsrc,_⟩ := hp x.labels
  rw [x.read_eq] at hc
  exact ⟨hc,hsrc,hl,hd,fun consume u => x.dispatch hn y consume u⟩

end CoulombDynamics.Workspace.Borrow.Listing
