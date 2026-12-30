module

public import CoulombDynamics.Partition.LeafContract
public import CoulombDynamics.Partition.Budget

/-!
# Uniform physical interface of a recursively partitioned step

The compiled list is chosen before the record system and the interval.
This quantifier order permits coherent control by a parent layout.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord
open scoped Matrix.Norms.L2Operator Classical
set_option synthInstance.maxSize 2048

abbrev Extra (u : Overhead) (H S : ℕ) := Fin (S * u H)
abbrev Registers (u : Overhead) (H S w m g : ℕ) := Array S w m g ⊕ Extra u H S

def System.rootInput {n m g N w S : ℕ} {σ V : Type}
    (D : System n m g N w σ V) (p : Span V) (u : Overhead) (H : ℕ)
    (hfit : p.count ≤ p.slots N) (hS : p.slots N ≤ S) :
    D.Data p ↪ Bits (Registers u H S w m g) :=
  (D.encodeAt p hfit hS).trans (pad _ (Extra u H S))

def Drives (leaf u : Overhead) : Prop :=
  ∀ {N Q P H m g w S : ℕ}, 128 ≤ Q → Q+1 ≤ w → w ≤ H →
    1 ≤ N → 2*N ≤ 2^Q → 1 ≤ S → S ≤ 2*N → m ≤ 2^H → g ≤ 2^H →
    1 ≤ P → P ≤ Q+1 →
    ∀ q : Program (LeafBus Q w m g ⊕ Fin (leaf H)), q.length ≤ leaf H → Sends q 0 0 →
    ∃ a : Program (Registers u H S w m g), a.length ≤ S * u H ∧
      RunsIn a (3^(treeDepth Q N+1) * u H) ∧ Sends a 0 0 ∧
      ∀ {n : ℕ} {σ V : Type} (D : System n m g N w σ V) {ξ T : ℝ},
        0 ≤ ξ → ξ ≤ 1 / 256 → 0 ≤ T → T ≤ step Q →
        Ready D Q P ξ T (Real.exp (-(Q:ℝ)/4)) q →
        ∀ (p : Span V) (h : D.Valid p Q P ξ T) (hS : p.slots N ≤ S),
        ‖Program.eval a * encode (D.rootInput p u H h.fits hS) -
          encode (D.rootInput p u H h.fits hS) * D.target p T‖ ≤
          (u H : ℝ) * (N:ℝ)^2 * Real.exp (-(Q:ℝ)/4)

end CoulombDynamics.Partition.Window
