module

public import CoulombDynamics.Partition.TreeSpec
public import CoulombDynamics.Uniform.Stream.Walk
public import CoulombDynamics.Execution.Source

/-!
# Bounded streaming compiler for one physical partition tree
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Partition.Window

open Execution ColorWord

open scoped Matrix.Norms.L2Operator Classical
set_option synthInstance.maxSize 2048

def Streams (leaf u : Overhead) : Prop :=
  ∀ {N Q P H m g w S : ℕ}, 128 ≤ Q → Q+1 ≤ w → w ≤ H →
    1 ≤ N → 2*N ≤ 2^Q → 1 ≤ S → S ≤ 2*N → m ≤ 2^H → g ≤ 2^H →
    1 ≤ P → P ≤ Q+1 →
    ∀ q : Program (LeafBus Q w m g ⊕ Fin (leaf H)), q.length ≤ leaf H → Sends q 0 0 →
    ∃ a : Program (Registers u H S w m g),
      (Program.Sourced q → Program.Sourced a) ∧
      Nonempty (Uniform.Walk S (u H) (u H) a) ∧ a.length ≤ S * u H ∧
      RunsIn a (3^(treeDepth Q N+1) * u H) ∧ Sends a 0 0 ∧
      ∀ {n : ℕ} {σ V : Type} (D : System n m g N w σ V) {ξ T : ℝ},
        0 ≤ ξ → ξ ≤ 1 / 256 → 0 ≤ T → T ≤ step Q →
        Ready D Q P ξ T (Real.exp (-(Q:ℝ)/4)) q →
        ∀ (p : Span V) (h : D.Valid p Q P ξ T) (hS : p.slots N ≤ S),
        ‖Program.eval a * encode (D.rootInput p u H h.fits hS) -
          encode (D.rootInput p u H h.fits hS) * D.target p T‖ ≤
          (u H : ℝ) * (N:ℝ)^2 * Real.exp (-(Q:ℝ)/4)

theorem Streams.drives {leaf u : Overhead} (h : Streams leaf u) : Drives leaf u := by
  intro N Q P H m g w S hQ h₁ h₂ hN hN' hS hS' hm hg hP hP' q hq hq'
  obtain ⟨a,_,_,ha⟩ := h hQ h₁ h₂ hN hN' hS hS' hm hg hP hP' q hq hq'
  exact ⟨a,ha⟩

end CoulombDynamics.Partition.Window
