module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Execution.Relabel
public import CoulombDynamics.Workspace.Borrow.SingleCall
public import CoulombDynamics.Workspace.Borrow.ProjectionBound
public import CoulombDynamics.Partition.SignalMask

/-!
# The physical signal register as a seed for in-place routing

The circuit uses the actual seed, interpolation and activation wires.
Unused activation branches and both interpolation padding labels act by
identity. The reflection scratch is untouched during routing.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
open CoulombDynamics.Partition
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

abbrev Tags (S : Type) (K : ℕ) := (Bits S × (Fin K ⊕ Bool)) × Fin 4

variable {α D S A : Type} {K n m w a : ℕ}

def tagCode (S : Type) (K : ℕ) : Tags S K ↪ Bits (SignalPlan.Signal S K) :=
  Tag.encodeTag (Register.pair (Function.Embedding.refl _) (Wall.label K))

def signalOrder (α S : Type) (K : ℕ) : α × Tags S K ≃ SignalPlan.Joint α S K where
  toFun x := (((x.1,x.2.1.1),x.2.1.2),x.2.2)
  invFun y := (y.1.1.1,((y.1.1.2,y.1.2),y.2))
  left_inv _ := rfl
  right_inv _ := rfl

def signalAt (n : ℕ) (D A S : Type) [Fintype S] [Address S] (K : ℕ) :
    Wires n D (SignalPlan.Signal S K ⊕ A) ↪ SignalPlan.Bank (Wires n D A) S K where
  toFun
    | .inl i => .inl (.inl (.inl (.inl (.inl (.inl i)))))
    | .inr (.inl j) => .inl (SignalPlan.scope _ _ _ j)
    | .inr (.inr i) => .inl (.inl (.inl (.inl (.inl (.inr i)))))
  inj' := by
    rintro (i|(((b|b)|b)|b)|i) (j|(((t|t)|t)|t)|j) h <;> simp_all [SignalPlan.scope]

theorem signal_embedding (n : ℕ) (c : α ↪ Bits D) (A S : Type) [Fintype S] [Address S] (K : ℕ) :
    (seeded A c (tagCode S K) (fun _ => Equiv.refl (Fin n))).trans
      (extendBits (signalAt n D A S K)) =
    (signalOrder (Fin n → α) S K).toEmbedding.trans
      (SignalPlan.cleanJoint (initial n A c) S K) := by
  apply Function.Embedding.ext
  intro x
  apply bits_ext (signalAt n D A S K)
  · rw [Function.Embedding.trans_apply,extendBits_comp]
    funext i
    rcases i with i|(((b|b)|b)|b)|i <;> rfl
  rw [Function.Embedding.trans_apply,rest_extendBits]
  funext i
  obtain ⟨i,hi⟩ := i
  rcases i with (((((d|a)|s)|j)|b)|b)|u
  · exact False.elim (hi ⟨.inl d,rfl⟩)
  · exact False.elim (hi ⟨.inr (.inr a),rfl⟩)
  · exact False.elim (hi ⟨.inr (.inl (.inl (.inl (.inl s)))),rfl⟩)
  · exact False.elim (hi ⟨.inr (.inl (.inl (.inl (.inr j)))),rfl⟩)
  · exact False.elim (hi ⟨.inr (.inl (.inl (.inr b))),rfl⟩)
  · exact False.elim (hi ⟨.inr (.inl (.inr b)),rfl⟩)
  rfl

def taggedChoice [DecidableEq α] (U : Fin K → Bits S → Matrix α α ℂ)
    (z : Tags S K) : Matrix α α ℂ :=
  if z.2 = 0 then Sum.elim (fun j => U j z.1.1) (fun _ => 1) z.1.2 else 1

variable [Fintype S] [Address S] [DecidableEq S] [Fintype α] [DecidableEq α]

theorem equiv_intertwine {β : Type} [Fintype β] [DecidableEq β] (f : α ≃ β)
    (U : Matrix α α ℂ) (V : Matrix β β ℂ) (h : ∀ x y, V (f x) (f y) = U x y) :
    V * encode f.toEmbedding = encode f.toEmbedding * U := by
  apply on_basis
  intro y
  funext x
  obtain ⟨x,rfl⟩ := f.surjective x
  rw [← mulVec_mulVec,encode_ket,mulVec_ket,← mulVec_mulVec]
  change _ = (encode f.toEmbedding *ᵥ (U *ᵥ ket y)) (f.toEmbedding x)
  rw [encode_on,mulVec_ket]
  exact h _ _

omit [Fintype α] [DecidableEq S] [Address S] in
theorem choice_entry (U : Fin K → Bits S → Matrix α α ℂ)
    (x y : α × Tags S K) :
    SignalPlan.plain U (signalOrder α S K x) (signalOrder α S K y) =
      blockDiagonal (taggedChoice U) x y := by
  obtain ⟨x,⟨z,j⟩,b⟩ := x
  obtain ⟨y,⟨z',j'⟩,b'⟩ := y
  by_cases hb : b = b'
  · subst b'
    by_cases ha : b = 0
    · subst b
      by_cases hj : j = j'
      · subst j'
        cases j <;>
          simp [SignalPlan.plain,Partition.controlled,Register.unsigned,signalOrder,
            taggedChoice,blockDiagonal_apply,Matrix.one_apply]
        split_ifs <;> grind
      simp [SignalPlan.plain,Partition.controlled,Register.unsigned,signalOrder,
        blockDiagonal_apply,hj]
    simp [SignalPlan.plain,Partition.controlled,signalOrder,taggedChoice,blockDiagonal_apply,
      Matrix.one_apply,ha]
    split_ifs <;> grind
  simp [SignalPlan.plain,Partition.controlled,signalOrder,blockDiagonal_apply,hb]

omit [Address S] in
theorem choice_intertwine (U : Fin K → Bits S → Matrix α α ℂ) :
    SignalPlan.plain U * encode (signalOrder α S K).toEmbedding =
      encode (signalOrder α S K).toEmbedding * blockDiagonal (taggedChoice U) :=
  equiv_intertwine (signalOrder α S K) _ _ (choice_entry U)

theorem mask_intertwine (P : Matrix α α ℂ) :
    SignalPlan.mask P S K * encode (signalOrder α S K).toEmbedding =
      encode (signalOrder α S K).toEmbedding * blockDiagonal (fun _ : Tags S K => P) := by
  apply equiv_intertwine (signalOrder α S K)
  rintro ⟨x,⟨z,j⟩,b⟩ ⟨y,⟨z',j'⟩,b'⟩
  simp only [SignalPlan.mask,signalOrder,Equiv.coe_fn_mk,blockDiagonal_apply,Prod.mk.injEq]
  split_ifs <;> grind

end CoulombDynamics.Workspace.Borrow
