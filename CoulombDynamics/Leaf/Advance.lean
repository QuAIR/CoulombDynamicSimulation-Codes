module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.PlaceStep

/-!
# Between-call increments on the shared signal

Only the signal and counter bits are read. The increment is exact
modulo the counter capacity even on the last value and at width zero.
The code allocates no copy of the data register.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace Function.Embedding

namespace Layout

set_option synthInstance.maxSize 1024

variable {D S : Type} [Fintype D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
  {p b c : ℕ}

def tick (x : Reg D S p b c) : Reg D S p b c :=
  ((Counter.increment (Bits D) (0 : Bits S) (Grid.capacity p) x.1.1, x.1.2),x.2)


omit [DecidableEq D] [DecidableEq S] [Address S] in
theorem tick_entry (y x : Reg D S p b c) :
    lift (fun _ => Counter.advance (0 : Bits S) (Grid.capacity p)) y x =
      if y = tick x then 1 else 0 := by
  rw [lift_entry, Counter.advance, encode_apply]
  have he : y = tick x ↔ y.2 = x.2 ∧ y.1.2 = x.1.2 ∧
      y.1.1 = Counter.increment (Bits D) (0 : Bits S) (Grid.capacity p) x.1.1 := by
    exact ⟨fun h => h.symm ▸ ⟨rfl,rfl,rfl⟩,
      fun h => Prod.ext (Prod.ext h.2.2 h.2.1) h.1⟩
  simp only [Equiv.coe_toEmbedding, he, ite_and]

def tickWires (D S : Type) (p b c : ℕ) (A : Type) :
    (S ⊕ Fin (countBits p) ⊕ A) ↪ (All D S p b c ⊕ A) where
  toFun
    | .inl s => .inl (.inr (.inl s))
    | .inr (.inl j) => .inl (.inr (.inr (.inl j)))
    | .inr (.inr a) => .inr a
  inj' := by rintro (s|j|a) (s'|j'|a') h <;> simp_all

def tickCode (D S : Type) [Fintype S] [Address S] [DecidableEq S] (p b c : ℕ) :=
  Code.onWires (tickWires D S p b c _) (Workspace.Counter.increment S (countBits p))

theorem tick_sends (x : Reg D S p b c) :
    Sends (Code.compile (tickCode D S p b c))
      (Sum.elim (encodeReg D S p b c x) 0) (Sum.elim (encodeReg D S p b c (tick x)) 0) := by
  rw [tickCode, Code.compile_onWires]
  apply Sends.onWires
  · have h := Workspace.Counter.increment_sends x.1.1.1.2 (counter p x.1.1.2)
    rw [counter_succ, ← apply_ite (counter p)] at h
    convert h using 1
    · funext j
      rcases j with _|_|_ <;> rfl
    · funext j
      rcases j with _|_|_ <;> rfl
  · rw [rest_eq_iff]
    rintro ((d|s|i|f)|a) hn
    · rfl
    · exact False.elim (hn ⟨.inl s,rfl⟩)
    · exact False.elim (hn ⟨.inr (.inl i),rfl⟩)
    · rfl
    · rfl

def advance (D S : Type) [Fintype D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (p b c : ℕ) :
    Exact (encodeReg D S p b c) (lift (fun _ => Counter.advance (0 : Bits S) (Grid.capacity p))) := by
  refine Exact.byColumns (tickCode D S p b c) ?_
  intro x
  simp only [tick_entry, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact tick_sends x

def advanceGates (s p : ℕ) := 288*p^2 + 1584*p + 10*s + 146
def advanceWidth (s p : ℕ) := 24*p^2 + 133*p + s + 13

theorem gates_advance (D S : Type) [Fintype D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (p b c : ℕ) : (advance D S p b c).gates ≤ advanceGates (Fintype.card S) p := by
  dsimp only [Exact.gates, advance, Exact.byColumns]
  rw [tickCode, Code.length_onWires, advanceGates]
  apply (Workspace.Counter.increment_length S _).trans
  gcongr <;> exact countBits_le _

theorem width_advance (D S : Type) [Fintype D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]
    (p b c : ℕ) : (advance D S p b c).width ≤ advanceWidth (Fintype.card S) p := by
  apply (Workspace.Counter.card_work S (countBits p)).trans
  unfold advanceWidth
  gcongr <;> exact countBits_le _

end Layout
end CoulombDynamics.Leaf
