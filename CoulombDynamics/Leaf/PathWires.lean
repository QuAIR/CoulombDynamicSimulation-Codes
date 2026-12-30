module

public import CoulombDynamics.Leaf.PathBlock

/-!
# Binary address and failure wires

Two flag qubits distinguish the initial subspace, the shared success
label, and the two possible failure directions. The unitary acts by the
identity on all unused binary states.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator
open CoulombDynamics.Execution

namespace PathWires

abbrev Wires (W : Type) := W ⊕ Unit ⊕ Unit

theorem count (W : Type) [Fintype W] : Fintype.card (Wires W) = Fintype.card W + 2 := by
  simp [Wires]

variable {W : Type} {ι α β : Type*}

def flags (x : Bits W) (a b : Bit) : Bits (Wires W) :=
  Sum.elim x (Sum.elim (fun _ => a) (fun _ => b))

@[simp] theorem flags_eq {x y : Bits W} {a b c d : Bit} :
    flags x a b = flags y c d ↔ x = y ∧ a = c ∧ b = d := by
  constructor
  · intro he
    exact ⟨funext fun i => congrFun he (.inl i),congrFun he (.inr (.inl ())),
      congrFun he (.inr (.inr ()))⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

def blank (ι : Type*) (W : Type) : ι ↪ ι × Bits (Wires W) :=
  ⟨fun i => (i,0),fun _ _ h => congrArg Prod.fst h⟩

def address (e : Bits W ≃ α) : Channel.Register ι α → ι × Bits (Wires W)
  | .inl (.inl (i,u)) => (i, flags (e.symm u) 0 1)
  | .inl (.inr (.inl (i,u))) => (i, flags (e.symm u) 1 0)
  | .inl (.inr (.inr (i,u))) => (i, flags (e.symm u) 1 1)
  | .inr i => (i, flags 0 0 0)

def place (e : Bits W ≃ α) : Channel.Register ι α ↪ ι × Bits (Wires W) where
  toFun := address e
  inj' := by
    rintro ((⟨i,a⟩|⟨i,a⟩|⟨i,a⟩)|i) ((⟨j,b⟩|⟨j,b⟩|⟨j,b⟩)|j) <;>
      simp [address,Bit]

theorem right_blank (e : Bits W ≃ α) :
    (Function.Embedding.inr : ι ↪ Channel.Register ι α).trans (place e) = blank ι W := by
  apply Function.Embedding.ext
  intro i
  refine Prod.ext rfl ?_
  funext j
  rcases j with _|_|_ <;> rfl

variable [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]

theorem compression (f : ι ↪ α) (e : α ↪ β) (U : Matrix α α ℂ) :
    (encode (f.trans e))ᴴ * Execution.complete e U * encode (f.trans e) =
      (encode f)ᴴ * U * encode f := by
  rw [encode_trans,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (Execution.complete e U),Execution.complete_apply]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (encode f)ᴴ (encode e)ᴴ,encode_isometry,Matrix.mul_one]

end PathWires

def BinaryPath (W : Type) [Fintype W] [DecidableEq W] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ℝ) (X : Matrix ι ι ℂ) : Prop :=
  let E := encode (PathWires.blank ι W)
  ∃ U : Matrix (ι × Bits (PathWires.Wires W)) (ι × Bits (PathWires.Wires W)) ℂ,
    Uᴴ * U = 1 ∧ a • (Eᴴ * U * E) = X

theorem UnitaryPath.binary {W : Type} [Fintype W] [DecidableEq W] {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {a : ℝ} {X : Matrix ι ι ℂ}
    (h : UnitaryPath α a X) (e : Bits W ≃ α) : BinaryPath W a X := by
  obtain ⟨_,U,hu,hX⟩ := h
  refine ⟨Execution.complete (PathWires.place e) U,?_,?_⟩
  · rw [complete_star,complete_mul,hu,complete_one]
  · rw [← PathWires.right_blank e,PathWires.compression]
    exact hX

end CoulombDynamics.Leaf
