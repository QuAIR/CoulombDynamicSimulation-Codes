module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Columns

/-!
# Allocating active wires and surrounding a procedure by a reversible load
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Procedure

open Execution Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {D X α : Type} [Fintype D] [DecidableEq D] [Fintype X] [Address X] [DecidableEq X]
  [Fintype α] [DecidableEq α] {e d : α ↪ Bits D} {A : Matrix α α ℂ}
  {v w a b : ℕ} {r : ℝ}

def allocate (p : Procedure (D ⊕ X)) : Procedure D where
  Aux := X ⊕ p.Aux
  program := Program.onWires (Equiv.sumAssoc D X p.Aux).toEmbedding p.program

variable {p : Procedure (D ⊕ X)}

omit [Fintype D] in
theorem Fits.allocate (hp : p.Fits v a) :
    p.allocate.Fits (Fintype.card X + v) a := by
  refine ⟨?_,?_,hp.depth.map _⟩
  · change Fintype.card (X ⊕ p.Aux) ≤ _
    rw [Fintype.card_sum]
    exact Nat.add_le_add_left hp.memory _
  simp only [Procedure.allocate,Program.length_onWires]
  exact hp.length.trans (Nat.le_add_left _ _)

theorem Idle.allocate (hp : p.Idle) : p.allocate.Idle :=
  Sends.onWires _ hp rfl

omit [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
  [Fintype α] [DecidableEq α] in
theorem rebracket (X Y : Type) (e : α ↪ Bits D) :
    ((e.trans (pad D X)).trans (pad (D ⊕ X) Y)).trans
      (extendBits (Equiv.sumAssoc D X Y).toEmbedding) = e.trans (pad D (X ⊕ Y)) := by
  apply Function.Embedding.ext
  intro i
  funext w
  obtain ⟨q,rfl⟩ := (Equiv.sumAssoc D X Y).surjective w
  change (extendBits (Equiv.sumAssoc D X Y).toEmbedding _ ∘ (Equiv.sumAssoc D X Y).toEmbedding) q = _
  rw [extendBits_comp]
  rcases q with (q|q)|q <;> rfl

theorem Acts.allocate (hp : p.Acts (e.trans (pad D X)) A r) : p.allocate.Acts e A r := by
  have hc := hp.clean.onWires (Equiv.sumAssoc D X p.Aux).toEmbedding
  rw [rebracket] at hc
  exact hc.operator hp.nonneg

variable {c q : Procedure D}

def MovesOn (c : Procedure D) (e d : α ↪ Bits D) :=
  ∀ x, Sends c.program (pad D c.Aux (e x)) (pad D c.Aux (d x))

omit [Fintype α] [DecidableEq α] [Address X] in
theorem MovesOn.onWires (h : c.MovesOn e d) (j : c.Aux ↪ X) (x : α) :
    Sends (Program.onWires (wires j) c.program) ((e.trans (pad D X)) x)
      ((d.trans (pad D X)) x) := by
  rw [← enlarge j e,← enlarge j d]
  apply Sends.onWires
  · simp only [Function.Embedding.trans_apply,extendBits_comp]
    exact h x
  simp only [Function.Embedding.trans_apply,rest_extendBits]

def bracket (c q : Procedure D) : Procedure D where
  Aux := c.Aux ⊕ q.Aux
  program := Program.onWires (wires Function.Embedding.inl) c.program ++
    Program.onWires (wires Function.Embedding.inr) q.program ++
    Program.inverse (Program.onWires (wires Function.Embedding.inl) c.program)

omit [Fintype D] in
theorem Fits.bracket (hc : c.Fits v a) (hq : q.Fits w b) :
    (c.bracket q).Fits (2*v+w) (2*a+b) := by
  refine ⟨?_,?_,?_⟩
  · change Fintype.card (c.Aux ⊕ q.Aux) ≤ _
    rw [Fintype.card_sum]
    exact Nat.add_le_add (hc.memory.trans (by omega)) hq.memory
  · simp only [Procedure.bracket,List.length_append,Program.length_onWires,Program.length_inverse]
    have := hc.length
    have := hq.length
    omega
  rw [show 2*a+b = a+b+a by omega]
  exact ((hc.depth.map _).serial (hq.depth.map _)).serial (hc.depth.map _).inverse

theorem Idle.bracket (hc : c.Idle) (hq : q.Idle) : (c.bracket q).Idle :=
  ((hc.onWires Function.Embedding.inl).append (hq.onWires Function.Embedding.inr)).append
    (hc.onWires Function.Embedding.inl).inverse

theorem MovesOn.bracket (hc : c.MovesOn e d) (hq : q.Acts d A r) :
    (c.bracket q).Acts e A r :=
  CleanMap.staged (hc.onWires (Function.Embedding.inl (β := q.Aux)))
    (Maps.onWires (show q.Maps d d A r from hq) (Function.Embedding.inr (α := c.Aux)))

end CoulombDynamics.Partition.Procedure
