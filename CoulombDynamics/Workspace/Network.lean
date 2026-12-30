module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Execution.Basis
public import CoulombDynamics.Execution.Labelled
public import CoulombDynamics.Execution.Registers

/-!
# Composable Boolean networks

A forward pass may leave intermediate Boolean values in fresh memory.
A designated result is copied out before reversing this entire pass.
This pays for uncomputation only once, including nested arithmetic.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution Function.Embedding

abbrev Word (w : ℕ) := Bits (Fin w)

def value {w : ℕ} (x : Word w) : ℕ := (finFunctionFinEquiv x).val

def triple {I O A : Type} (x : Bits I) (y : Bits O) (g : Bits A) : Bits (I ⊕ O ⊕ A) :=
  Sum.elim x (Sum.elim y g)

/-- A typed, reversible forward pass with the actual (unswept) gate list. -/
structure Network (I O : Type) [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] where
  Mem : Type
  [finite : Fintype Mem]
  [eq : DecidableEq Mem]
  [address : Address Mem]
  run : Bits I → Bits O
  body : Code (I ⊕ O ⊕ Mem)
  labelled : Code.Labelled 1 body
  correct : ∀ x, ∃ g, Sends (Code.compile body) (triple x 0 0) (triple x (run x) g)

attribute [instance] Network.finite Network.eq Network.address

namespace Network

variable {I O V A B : Type}

def first : (I ⊕ O ⊕ A) ↪ (I ⊕ V ⊕ O ⊕ A ⊕ B) :=
  sumMap (Function.Embedding.refl I) ((sumMap (Function.Embedding.refl O) inl).trans inr)

def second : (O ⊕ V ⊕ B) ↪ (I ⊕ V ⊕ O ⊕ A ⊕ B) where
  toFun
    | .inl i => .inr (.inr (.inl i))
    | .inr (.inl v) => .inr (.inl v)
    | .inr (.inr b) => .inr (.inr (.inr (.inr b)))
  inj' := by
    rintro (i|v|b) (i'|v'|b') h <;> simp_all

def leftBranch : (I ⊕ O ⊕ A) ↪ (I ⊕ (O ⊕ V) ⊕ (A ⊕ B)) :=
  sumMap (Function.Embedding.refl I) (sumMap inl inl)

def rightBranch : (I ⊕ V ⊕ B) ↪ (I ⊕ (O ⊕ V) ⊕ (A ⊕ B)) :=
  sumMap (Function.Embedding.refl I) (sumMap inr inr)

variable [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]
  [Fintype V] [DecidableEq V]

omit [Address O] in
theorem printable (p : Network I O) : Code.Printable 1 p.body := p.labelled.printable

def cost (p : Network I O) : ℕ := p.body.length

def memory (p : Network I O) : ℕ := Fintype.card p.Mem

def thenNet (p : Network I O) (q : Network O V) : Network I V where
  Mem := O ⊕ p.Mem ⊕ q.Mem
  run x := q.run (p.run x)
  body := Code.onWires first p.body ++ Code.onWires second q.body
  labelled := (p.labelled.onWires _).append (q.labelled.onWires _)
  correct x := by
    obtain ⟨g,hg⟩ := p.correct x
    obtain ⟨j,hj⟩ := q.correct (p.run x)
    refine ⟨triple (p.run x) g j, ?_⟩
    rw [Code.compile_append, Code.compile_onWires, Code.compile_onWires]
    let mid : Bits (I ⊕ V ⊕ O ⊕ p.Mem ⊕ q.Mem) := triple x 0 (triple (p.run x) g 0)
    apply Sends.append (y:=mid)
    · apply Sends.onWires
      · convert hg using 1
        · funext w
          rcases w with i|o|a <;> rfl
        · funext w
          rcases w with i|o|a <;> rfl
      · rw [rest_eq_iff]
        rintro (i|v|o|a|b) h
        · rfl
        · rfl
        · exact False.elim (h ⟨.inr (.inl o),rfl⟩)
        · exact False.elim (h ⟨.inr (.inr a),rfl⟩)
        · rfl
    · apply Sends.onWires
      · convert hj using 1
        · funext w
          rcases w with o|v|b <;> rfl
        · funext w
          rcases w with o|v|b <;> rfl
      · rw [rest_eq_iff]
        rintro (i|v|o|a|b) h
        · rfl
        · exact False.elim (h ⟨.inr (.inl v),rfl⟩)
        · rfl
        · rfl
        · exact False.elim (h ⟨.inr (.inr b),rfl⟩)

def fork (p : Network I O) (q : Network I V) : Network I (O ⊕ V) where
  Mem := p.Mem ⊕ q.Mem
  run x := Sum.elim (p.run x) (q.run x)
  body := Code.onWires leftBranch p.body ++ Code.onWires rightBranch q.body
  labelled := (p.labelled.onWires _).append (q.labelled.onWires _)
  correct x := by
    obtain ⟨g,hg⟩ := p.correct x
    obtain ⟨j,hj⟩ := q.correct x
    refine ⟨Sum.elim g j, ?_⟩
    rw [Code.compile_append, Code.compile_onWires, Code.compile_onWires]
    let mid : Bits (I ⊕ (O ⊕ V) ⊕ (p.Mem ⊕ q.Mem)) :=
      triple x (Sum.elim (p.run x) 0) (Sum.elim g 0)
    apply Sends.append (y:=mid)
    · apply Sends.onWires
      · convert hg using 1
        · funext w
          rcases w with i|o|a <;> rfl
        · funext w
          rcases w with i|o|a <;> rfl
      · rw [rest_eq_iff]
        rintro (i|(o|v)|a|b) h
        · rfl
        · exact False.elim (h ⟨.inr (.inl o),rfl⟩)
        · rfl
        · exact False.elim (h ⟨.inr (.inr a),rfl⟩)
        · rfl
    · apply Sends.onWires
      · convert hj using 1
        · funext w
          rcases w with i|v|b <;> rfl
        · funext w
          rcases w with i|v|b <;> rfl
      · rw [rest_eq_iff]
        rintro (i|(o|v)|a|b) h
        · rfl
        · rfl
        · exact False.elim (h ⟨.inr (.inl v),rfl⟩)
        · rfl
        · exact False.elim (h ⟨.inr (.inr b),rfl⟩)

@[simp] theorem run_thenNet (p : Network I O) (q : Network O V) (x : Bits I) :
    (p.thenNet q).run x = q.run (p.run x) := rfl

omit [Address O] in
@[simp] theorem run_fork (p : Network I O) (q : Network I V) (x : Bits I) :
    (p.fork q).run x = Sum.elim (p.run x) (q.run x) := rfl

@[simp] theorem cost_thenNet (p : Network I O) (q : Network O V) :
    (p.thenNet q).cost = p.cost + q.cost := by simp [cost, thenNet]

omit [Address O] in
@[simp] theorem cost_fork (p : Network I O) (q : Network I V) :
    (p.fork q).cost = p.cost + q.cost := by simp [cost, fork]

@[simp] theorem memory_thenNet (p : Network I O) (q : Network O V) :
    (p.thenNet q).memory = Fintype.card O + (p.memory + q.memory) := by
  change Fintype.card (O ⊕ p.Mem ⊕ q.Mem) = _
  simp [memory]

omit [Address O] in
@[simp] theorem memory_fork (p : Network I O) (q : Network I V) :
    (p.fork q).memory = p.memory + q.memory := by
  change Fintype.card (p.Mem ⊕ q.Mem) = _
  simp [memory]

end Network
end CoulombDynamics.Workspace
