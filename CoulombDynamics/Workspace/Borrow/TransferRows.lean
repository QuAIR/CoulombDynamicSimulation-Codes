module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Patch

/-!
# Transferring a selected subarray into an empty window

On a legal control word the matching graph is the graph of the two
embeddings, even though the set of matched vertices depends on the keys.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution
open scoped Classical
variable {A B C I X K : Type} {m : ℕ}

def pruned (t : K ↪ A) (x : A → Bits I) (a : A) : Bits I :=
  if a ∈ Set.range t then 0 else x a

theorem pruned_eq_iff (t : K ↪ A) (x y : A → Bits I) :
    pruned t x = pruned t y ↔ ∀ a, a ∉ Set.range t → x a = y a := by
  constructor
  · intro h a ha
    simpa [pruned,ha] using congrFun h a
  intro h
  funext a
  by_cases ha : a ∈ Set.range t
  · simp [pruned,ha]
  simp [pruned,ha,h _ ha]

namespace Patch

variable [Fintype X] [DecidableEq X] (p : Patch C A B) (g : C → Routing.Guard X m)

structure Graph (z : Bits X) (take : K ↪ A) (put : K ↪ B) : Prop where
  enabled (i : C) : (g i).bit z = 1 → ∃ k, p.src i = take k ∧ p.dst i = put k
  present (k : K) : ∃ i, (g i).bit z = 1 ∧ p.src i = take k ∧ p.dst i = put k

variable {p g} {z : Bits X} {take : K ↪ A} {put : K ↪ B}

theorem Graph.apart (h : p.Graph g z take put) : p.AllClear g z := by
  intro i j hi hj hne
  obtain ⟨a,ha,ha'⟩ := h.enabled i hi
  obtain ⟨b,hb,hb'⟩ := h.enabled j hj
  have hn : a ≠ b := by
    rintro rfl
    exact hne (p.unique _ _ (ha.trans hb.symm) (ha'.trans hb'.symm))
  rw [ha,hb,ha',hb']
  exact ⟨take.injective.ne hn,put.injective.ne hn⟩

variable [Fintype C] [Address C] [Fintype I] [Address I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]

theorem Graph.moves (h : p.Graph g z take put) (x : A → Bits I) (y : B → Bits I)
    (hin : ∀ k, y (put k) = x (take k)) (hout : ∀ b, b ∉ Set.range put → y b = 0) :
    Moves (p.circuit g I) (wires m z x 0) (wires m z (pruned take x) y) := by
  refine p.matching g z h.apart (Address.entries _) (Address.nodup _) _ _ _ _ ?_ ?_ ?_
  · intro i _ hi
    obtain ⟨k,hk,hk'⟩ := h.enabled i hi
    rw [hk,hk',hin]
    simp [pruned]
  · intro a ha
    refine ite_eq_right ?_
    rintro ⟨k,rfl⟩
    obtain ⟨i,hi,he,_⟩ := h.present k
    exact ha i (by simp) hi he.symm
  intro b hb
  apply hout
  rintro ⟨k,rfl⟩
  obtain ⟨i,hi,_,he⟩ := h.present k
  exact hb i (by simp) hi he.symm

end Patch
end CoulombDynamics.Workspace.Borrow
