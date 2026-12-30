module

public import CoulombDynamics.Execution.Certified

/-!
# Native execution under an a priori gate bound
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution.Native

open Fermion

open Matrix

variable {α W : Type} [Fintype W] [Address W] [Fintype α]
    {e : α ↪ Bits W} {S : (α → ℂ) → Prop} {p : Program W} {ε G : ℝ} {A : Matrix α α ℂ}

/-- Independent of the choice of gates. Off the promised subspace,
the mathematical completion may act by any unitary. -/
def Completion (e : α ↪ Bits W) (S : (α → ℂ) → Prop) (A : Matrix α α ℂ) (ε : ℝ) :=
  {B : Operator (Fin (Fintype.card W)) // B ∈ unitaryGroup _ ℂ ∧ Implements (encoding e) S A ε B}

/-- Every environment runs the same completion, including on inputs
entangled with a reference. The event, time and syntax allowances are
functions of the stated gate bound alone. -/
def Within (e : α ↪ Bits W) (S : (α → ℂ) → Prop) (A : Matrix α α ℂ) (ε G : ℝ)
    (p : Program W) : Prop :=
  ∃ t : Completion e S A ε,
    (∀ env, ((circuit (physical p)).matrix env).val = t.val) ∧
    QuantumAlg.Algorithm.Solves
      (QuantumAlg.UnitaryExecution.Owned.algorithm (circuit (physical p)))
      (specification t.val t.property.1 ⌊G⌋₊)

theorem Certified.within (h : Certified e S p A ε) (hG : (p.length:ℝ) ≤ G) :
    Within e S A ε G p := by
  obtain ⟨B,hB,h₁,_,he,hc,ht,hs⟩ := h
  have hb := Nat.le_floor hG
  refine ⟨⟨B,hB,h₁⟩,he,?_⟩
  apply QuantumAlg.UnitaryExecution.Owned.main
  · exact fun env => Subtype.ext (he env)
  · exact hc.le.trans (Multiset.replicate_mono event hb)
  · exact ht.le.trans hb
  rw [hs]
  omega

end CoulombDynamics.Execution.Native
