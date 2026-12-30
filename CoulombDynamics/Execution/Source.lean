module

public import CoulombDynamics.Execution.Code

/-!
# Tracing each physical gate to a single source instruction
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix

variable {W U : Type}

theorem Instruction.inverse_gate (a : Instruction W) :
    a.inverse.gate = a.gate.inverse := by
  have same (n : ℕ) (h : n = 1 ∨ n = 2) (w : Fin n ↪ W)
      (A B : Operator (Fin n)) (ha : A ∈ unitaryGroup _ ℂ)
      (hb : B ∈ unitaryGroup _ ℂ) (he : A = B) :
      (⟨⟨n,h,A,ha⟩,w⟩ : Gate W) = ⟨⟨n,h,B,hb⟩,w⟩ := by
    subst B
    rfl
  cases a with
  | one t a =>
    apply same 1 (.inl rfl) (oneWire t) _ _ (unaryToken a.inverse).unitary
      (unaryToken a).inverse.unitary
    change a.inverse.matrix.submatrix (Equiv.funUnique (Fin 1) Bit) _ =
      (a.matrix.submatrix _ _)ᴴ
    rw [Pulse.matrix_inverse,conjTranspose_submatrix]
  | two t c h b a =>
    apply same 2 (.inr rfl) (twoWires t c h) _ _ (binaryToken b a.inverse).unitary
      (binaryToken b a).inverse.unitary
    change (blockDiagonal (whenBit b a.inverse.matrix)).submatrix (finTwoArrowEquiv Bit) _ =
      ((blockDiagonal (whenBit b a.matrix)).submatrix _ _)ᴴ
    rw [conjTranspose_submatrix,blockDiagonal_conjTranspose,Pulse.matrix_inverse]
    have hf : (fun i => (whenBit b a.matrix i)ᴴ) = whenBit b a.matrixᴴ := by
      funext i
      by_cases hi : i = b <;> simp [whenBit,hi]
    rw [hf]

namespace Program

def Sourced (p : Program W) : Prop := ∀ g ∈ p, ∃ a : Instruction W, a.gate = g

namespace Sourced

variable {p q : Program W}

theorem nil : Sourced ([] : Program W) := by simp [Sourced]

theorem compile (p : Code W) : Sourced (Code.compile p) := by
  intro g hg
  obtain ⟨a,_,ha⟩ := List.mem_map.mp hg
  exact ⟨a,ha⟩

theorem append (hp : Sourced p) (hq : Sourced q) : Sourced (p++q) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hp g) (hq g)

theorem inverse (hp : Sourced p) : Sourced (Program.inverse p) := by
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨a,rfl⟩ := hp _ (List.mem_reverse.mp hu)
  exact ⟨a.inverse,a.inverse_gate⟩

theorem onWires (hp : Sourced p) (e : W ↪ U) : Sourced (Program.onWires e p) := by
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨a,rfl⟩ := hp _ hu
  exact ⟨a.map e,a.gate_map e⟩

theorem flatMap {ι : Type} (l : List ι) {f : ι → Program W} (h : ∀ i, Sourced (f i)) :
    Sourced (l.flatMap f) := by
  intro g hg
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
  exact h i g hi

theorem code (h : Sourced p) : ∃ q : Code W, Code.compile q = p := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons g p ih =>
    obtain ⟨a,rfl⟩ := h g List.mem_cons_self
    obtain ⟨q,rfl⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    exact ⟨a::q,rfl⟩

end Sourced
end Program

end CoulombDynamics.Execution
