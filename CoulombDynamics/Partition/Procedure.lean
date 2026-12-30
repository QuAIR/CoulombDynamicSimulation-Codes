module

public import CoulombDynamics.Partition.Instances
public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Execution.Relabel

/-!
# Clean gate lists with their temporary wire type

The temporary register is existential at assembly time. Serial stages
may use disjoint temporary arrays. The final renaming uses a single
initial segment of the stated physical workspace.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Execution
open scoped Classical Matrix.Norms.L2Operator

structure Procedure (D : Type) where
  Aux : Type
  [finite : Fintype Aux]
  [eq : DecidableEq Aux]
  [address : Address Aux]
  program : Program (D ⊕ Aux)

attribute [instance] Procedure.finite Procedure.eq Procedure.address

namespace Procedure

variable {D X Y α : Type} [Fintype D] [DecidableEq D]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype α] [DecidableEq α] {A B : Matrix α α ℂ} {e : α ↪ Bits D}
  {v w a b : ℕ} {r s : ℝ}

structure Fits (p : Procedure D) (v a : ℕ) : Prop where
  memory : Fintype.card p.Aux ≤ v
  length : p.program.length ≤ v
  depth : RunsIn p.program a

def Idle (p : Procedure D) := Sends p.program 0 0

def Acts (p : Procedure D) (e : α ↪ Bits D) (A : Matrix α α ℂ) (r : ℝ) : Prop :=
  ‖Program.eval p.program * encode (e.trans (pad D p.Aux)) -
    encode (e.trans (pad D p.Aux)) * A‖ ≤ r

def nil (D : Type) : Procedure D where
  Aux := Empty
  program := []

variable {p q : Procedure D}

omit [Fintype D] in
theorem Fits.weaken (hp : p.Fits v a) (hv : v ≤ w) (ha : a ≤ b) : p.Fits w b :=
  ⟨hp.memory.trans hv,hp.length.trans hv,hp.depth.weaken ha⟩

omit [Fintype D] in
theorem nil_fits : (nil D).Fits 0 0 :=
  ⟨(show Fintype.card Empty = 0 from Fintype.card_eq_zero).le,le_rfl,RunsIn.empty⟩

theorem nil_idle : (nil D).Idle := by
  change Sends ([] : Program (D ⊕ Empty)) 0 0
  rw [Sends,Program.eval_nil,Matrix.one_mulVec]

theorem nil_acts (e : α ↪ Bits D) (hr : 0 ≤ r) : (nil D).Acts e 1 r := by
  change ‖Program.eval ([] : Program (D ⊕ Empty)) * encode (e.trans (pad D Empty)) -
    encode (e.trans (pad D Empty)) * (1 : Matrix α α ℂ)‖ ≤ r
  rw [Program.eval_nil,Matrix.one_mul,Matrix.mul_one,sub_self,norm_zero]
  exact hr

theorem Acts.weaken (hp : p.Acts e A r) (h : r ≤ s) : p.Acts e A s := le_trans hp h

theorem Acts.clean (hp : p.Acts e A r) :
    Clean (e.trans (pad D p.Aux)) (fun _ => True) p.program A r := Clean.of_operator hp

theorem Acts.nonneg (hp : p.Acts e A r) : 0 ≤ r := (norm_nonneg _).trans hp

def wires (j : X ↪ Y) : (D ⊕ X) ↪ (D ⊕ Y) :=
  Function.Embedding.sumMap (Function.Embedding.refl _) j

omit [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype α] [DecidableEq α] in
theorem enlarge (j : X ↪ Y) (e : α ↪ Bits D) :
    (e.trans (pad D X)).trans (extendBits (wires j)) = e.trans (pad D Y) := by
  apply Function.Embedding.ext
  intro x
  apply bits_ext (wires j)
  · rw [Function.Embedding.trans_apply,extendBits_comp]
    funext i
    cases i <;> rfl
  rw [Function.Embedding.trans_apply,rest_extendBits]
  funext i
  obtain ⟨i|i,h⟩ := i
  · exact False.elim (h ⟨.inl i,rfl⟩)
  rfl

theorem Acts.onWires (hp : p.Acts e A r) (j : p.Aux ↪ Y) :
    Clean (e.trans (pad D Y)) (fun _ => True)
      (Program.onWires (wires j) p.program) A r := by
  have hc := hp.clean.onWires (wires j)
  rwa [enlarge] at hc

theorem Idle.onWires (h : p.Idle) (j : p.Aux ↪ Y) :
    Sends (Program.onWires (wires j) p.program) 0 0 :=
  Sends.onWires _ h rfl

def serial (p q : Procedure D) : Procedure D where
  Aux := p.Aux ⊕ q.Aux
  program := Program.onWires (wires Function.Embedding.inl) p.program ++
    Program.onWires (wires Function.Embedding.inr) q.program

omit [Fintype D] in
theorem Fits.serial (hp : p.Fits v a) (hq : q.Fits w b) : (p.serial q).Fits (v+w) (a+b) := by
  refine ⟨?_,?_,(hp.depth.map _).serial (hq.depth.map _)⟩
  · change Fintype.card (p.Aux ⊕ q.Aux) ≤ _
    rw [Fintype.card_sum]
    exact Nat.add_le_add hp.memory hq.memory
  simp only [Procedure.serial,List.length_append,Program.length_onWires]
  exact Nat.add_le_add hp.length hq.length

theorem Idle.serial (hp : p.Idle) (hq : q.Idle) : (p.serial q).Idle :=
  (hp.onWires Function.Embedding.inl).append (hq.onWires Function.Embedding.inr)

theorem Acts.serial (hp : p.Acts e A r) (hq : q.Acts e B s) (ha : A ∈ Matrix.unitaryGroup _ ℂ) :
    (p.serial q).Acts e (B * A) (r+s) := by
  have hc := (hp.onWires (Function.Embedding.inl (β := q.Aux))).append
    (hq.onWires (Function.Embedding.inr (α := p.Aux))) ha (fun _ _ => trivial)
  exact hc.operator (add_nonneg hp.nonneg hq.nonneg)

end Procedure

end CoulombDynamics.Partition
