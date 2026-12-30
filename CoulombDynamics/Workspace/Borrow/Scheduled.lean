module

public import CoulombDynamics.Workspace.Borrow.Turn
public import CoulombDynamics.Execution.Scheduled
public import CoulombDynamics.Workspace.Borrow.Sourced
public import CoulombDynamics.Workspace.Borrow.PrintColor

/-!
# The same stream works for every supplied pairing

All schedules use a single list before relabeling. The canonical program
and its visit bounds do not depend on the external permutation. Every
data wire is translated by the compiled rotation followed by one read.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Listing

open Execution Model CoulombDynamics.FinalTime
open CoulombDynamics.Uniform.Machine

variable {n k m g w d l r b : ℕ} {p : Parameters} {T ε G : ℝ} {D A : Type}

def relabel (k : ℕ) (ord : Fin n ↪ Fin n) {a : Program (Wires n D A)}
    (x : Uniform.Walk l r d a) : Uniform.Walk l r d (mapProgram k ord a) :=
  x.onWires (number D A (rename k ord)).toEmbedding

theorem scheduled_uniform (hk : 2*k ≤ n)
    (h : Scheduled (Paired (donors n k hk)) (lab p T : Op n m g) ε w G d l r) :
    ∃ a : DataProgram n m g w, (a.length:ℝ) ≤ G ∧ RunsIn a d ∧
      Nonempty (Uniform.Walk l r r a) ∧ ∀ ord : Fin n ↪ Fin n,
        Clean (legal n m g _) (Paired (read hk ord)) (mapProgram k ord a) (lab p T) ε ∧
        (mapProgram k ord a).length = a.length ∧ RunsIn (mapProgram k ord a) d ∧
        Program.Printable r (mapProgram k ord a) ∧ Nonempty (Uniform.Walk l r r (mapProgram k ord a)) := by
  obtain ⟨a,ha,hg,hd,hsrc,⟨x⟩⟩ := h
  exact ⟨a,hg,hd,⟨x⟩,fun ord => ⟨clean hk ord ha,length _ _ _,run _ _ hd,
    map_printable k ord hsrc,⟨relabel k ord x⟩⟩⟩

theorem scheduled (hk : 2*k ≤ n) (ord : Fin n ↪ Fin n)
    (h : Scheduled (Paired (donors n k hk)) (lab p T : Op n m g) ε w G d l r) :
    Scheduled (Paired (read hk ord)) (lab p T : Op n m g) ε w G d l r := by
  obtain ⟨a,hg,hd,_,ha⟩ := scheduled_uniform hk h
  obtain ⟨he,hl,hr,hx⟩ := ha ord
  exact ⟨_,he,by rwa [hl],hr,hx⟩

theorem scheduled_all_pairs (hk : 2*k ≤ n)
    (h : Scheduled (Paired (donors n k hk)) (lab p T : Op n m g) ε w G d l r)
    (e : Pairing n k) : Scheduled (Paired e) (lab p T : Op n m g) ε w G d l r := by
  simpa only [covers] using scheduled hk (order e) h

def translateWire (hk : 2*k ≤ n) (hn : n ≤ 2^b) (ord : Fin n ↪ Fin n) :
    Wires n D A → Wires n D A
  | .inl (i,x) => .inl (ord (Turn.address n k b hk hn i),x)
  | .inr j => .inr j

theorem translate (hk : 2*k ≤ n) (hn : n ≤ 2^b) (ord : Fin n ↪ Fin n)
    (a : Gate (Wires n D A)) :
    (∀ i : Fin a.token.width, (mapGate k ord a).wires i = translateWire hk hn ord (a.wires i)) ∧
    a.token.width ≤ 2 ∧
    a.token.width * instructions Turn.code 1 ≤ 2 * factor Turn.code ∧
    storage Turn.code b ≤ factor Turn.code * (b+1) := by
  have h₂ : a.token.width ≤ 2 := (gate_calls k ord a).2
  refine ⟨?_,h₂,Nat.mul_le_mul h₂ (by simpa using (costs Turn.code 1 b).1),
    (costs Turn.code 1 b).2⟩
  intro i
  rw [gate_wire]
  rcases a.wires i with ⟨j,x⟩|z
  · exact Turn.read_wire hk hn ord j x
  rfl

end CoulombDynamics.Workspace.Borrow.Listing
