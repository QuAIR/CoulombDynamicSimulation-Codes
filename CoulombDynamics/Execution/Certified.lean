module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Execution.Native
public import CoulombDynamics.Execution.Relabel

/-!
# Connecting native QuantumAlg execution to the promised physical sector

An admissible mathematical completion acts on all binary words, with no
accuracy condition off the promised input space. We certify exact owned
execution of one such completion, and separately its phase-sensitive
action on encoded inputs. The resource counts are those of the same
compiled circuit.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Fermion Matrix

variable {α W : Type} [Fintype W] [Address W] [DecidableEq W] [Fintype α]

def Implements (e : α ↪ Bits W) (S : (α → ℂ) → Prop)
    (A : Matrix α α ℂ) (ε : ℝ) (B : Operator W) : Prop :=
  ∀ ψ, S ψ → ampNorm (B *ᵥ (encode e *ᵥ ψ) - encode e *ᵥ (A *ᵥ ψ)) ≤ ε * ampNorm ψ

namespace Native

omit [DecidableEq W] in
def encoding (e : α ↪ Bits W) : α ↪ Bits (Fin (Fintype.card W)) :=
  e.trans (extendBits (Address.number W).toEmbedding)

omit [DecidableEq W] in
def Certified (e : α ↪ Bits W) (S : (α → ℂ) → Prop) (p : Program W)
    (A : Matrix α α ℂ) (ε : ℝ) : Prop :=
  ∃ (B : Operator (Fin (Fintype.card W))) (hu : B ∈ unitaryGroup _ ℂ),
    Implements (encoding e) S A ε B ∧
    QuantumAlg.Algorithm.Solves
      (QuantumAlg.UnitaryExecution.Owned.algorithm (circuit (physical p)))
      (specification B hu p.length) ∧
    (∀ env, ((circuit (physical p)).matrix env).val = B) ∧
    (circuit (physical p)).eventCost = budget p.length ∧
    (circuit (physical p)).evaluatedEventDepth (fun _ => 1) = p.length ∧
    (circuit (physical p)).size = 2*p.length + 1

end Native

theorem Clean.certified {e : α ↪ Bits W} {S : (α → ℂ) → Prop} {p : Program W}
    {A : Matrix α α ℂ} {ε : ℝ} (h : Clean e S p A ε) :
    Native.Certified e S p A ε := by
  let q := Native.physical p
  have he : q.length = p.length := Native.length_physical p
  refine ⟨Program.eval q,Program.unitary q, h.onWires (Address.number W).toEmbedding,?_,
    Native.semantics q,?_,?_,?_⟩
  · simpa only [he] using Native.solves q _ (Program.unitary q) rfl
  · simpa only [he] using Native.events q
  · simpa only [he] using Native.time q
  · simpa only [he] using Native.size q

end CoulombDynamics.Execution
