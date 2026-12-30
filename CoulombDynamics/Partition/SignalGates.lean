module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Attached
public import CoulombDynamics.Partition.SeedSignal

/-!
# Preparing the complete untagged interpolation signal

The selector and seed operations act on disjoint wires. The map from
clean input to their physical joint state is an equality of rectangular
matrices, so the encoded data can already be entangled with other groups.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Register

open Matrix Execution Function.Embedding

variable {D S α : Type} {K : ℕ}

abbrev Wires (D S : Type) (K : ℕ) := (D ⊕ S) ⊕ Fin (K+1)

def blank (e : α ↪ Bits D) (S : Type) (K : ℕ) : α ↪ Bits (Wires D S K) :=
  (e.trans (pad D S)).trans (pad (D ⊕ S) _)

def signal (e : α ↪ Bits D) (S : Type) (K : ℕ) :
    (α × Bits S) × (Fin K ⊕ Bool) ↪ Bits (Wires D S K) :=
  pair (pair e (Function.Embedding.refl _)) (Wall.label K)

def load (D S : Type) [Fintype S] [Address S] (p : Fin K ⊕ Bool → ℝ) (hp : ∀ j, 0 ≤ p j) :
    Code (Wires D S K) :=
  Code.onWires inl (Code.onWires inr (Leaf.hadamardAll S)) ++
    Code.onWires inr (Wall.prepare p hp)

theorem load_length (D S : Type) [Fintype S] [Address S] (p : Fin K ⊕ Bool → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (load D S p hp).length = Fintype.card S + (K+1) := by
  simp [load, Wall.prepare_length]

theorem load_depth (D S : Type) [Fintype S] [Address S] [DecidableEq D] [DecidableEq S]
    (p : Fin K ⊕ Bool → ℝ) (hp : ∀ j, 0 ≤ p j) :
    RunsIn (Code.compile (load D S p hp)) (K+1) := by
  have hS := (Leaf.hadamardAll_parallel S).map (inr : S ↪ D ⊕ S)
  have hK := RunsIn.sequential (Code.compile (Wall.prepare p hp))
  rw [Code.length_compile, Wall.prepare_length] at hK
  simp only [load, Code.compile_append, Code.compile_onWires]
  exact (hS.tensor hK).weaken (by omega)

variable [Fintype D] [DecidableEq D] [Fintype S] [Address S] [DecidableEq S]

theorem load_eval (p : Fin K ⊕ Bool → ℝ) (hp : ∀ j, 0 ≤ p j) :
    Code.eval (load D S p hp) =
      Execution.tensor (Execution.tensor 1 (Code.eval (Leaf.hadamardAll S)))
        (Code.eval (Wall.prepare p hp)) := by
  rw [load, Code.eval_append, Code.eval_onWires, Code.eval_onWires, Code.eval_onWires,
    place_left, place_right, place_right, tensor_mul, one_mul, mul_one]

omit [Fintype D] [DecidableEq D] in
theorem seed_vector :
    Code.eval (Leaf.hadamardAll S) *ᵥ ket 0 =
      encode (Function.Embedding.refl (Bits S)) *ᵥ
        (fun _ => (Real.sqrt (Fintype.card (Bits S) : ℝ)⁻¹ : ℂ)) := by
  funext x
  rw [mulVec_ket, Leaf.hadamardAll_zero]
  simp [mulVec, dotProduct, Real.sqrt_inv]

theorem load_signal [Fintype α] [DecidableEq α]
    (e : α ↪ Bits D) (d : Fin K → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hd : a * (∑ i, |d i|) ≤ 1) :
    Code.eval (load D S (selectLaw d a) (selectLaw_nonneg d a ha hd)) * encode (blank e S K) =
      encode (signal e S K) * doubleInput α (Bits S) d a := by
  rw [load_eval, blank, encode_pad, encode_pad, tensor_attach, tensor_attach, Matrix.one_mul,
    signal, doubleInput, prepare, encode_stack, seedInput, prepare, encode_stack, Matrix.mul_one,
    seed_vector, Wall.prepare_ket _ _ (selectLaw_sum d a)]
  rw [encode_vector (Wall.label K)]

end CoulombDynamics.Partition.Register
