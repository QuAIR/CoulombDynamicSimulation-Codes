module

public import CoulombDynamics.Execution.Chain
public import CoulombDynamics.Execution.Relabel

/-!
# Changing an input numbering by renaming wires

The emitted gate bodies are unchanged. Only the record number in a
wire address is translated, leaving the work register untouched.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Fermion Model Matrix

variable {α : Type} [Fintype α] [DecidableEq α] {W D : Type}

theorem encode_reorder (σ : Equiv.Perm α) (ψ : α → ℂ) :
    encode σ.toEmbedding *ᵥ (ψ ∘ σ) = ψ := by
  funext x
  obtain ⟨a,rfl⟩ := σ.surjective x
  exact encode_on σ.toEmbedding _ _

omit [DecidableEq α] in
theorem commute_reorder (σ : Equiv.Perm α) (A : Matrix α α ℂ)
    (h : ∀ x y, A (σ x) (σ y) = A x y) (ψ : α → ℂ) :
    A *ᵥ (ψ ∘ σ) = (A *ᵥ ψ) ∘ σ := by
  funext x
  exact Fintype.sum_equiv σ _ _ (fun y => by simp only [h,Function.comp_apply])

variable [Fintype W] [DecidableEq W]

theorem Clean.reorder {e : α ↪ Bits W} {p : Program W} {S S' : (α → ℂ) → Prop}
    {A : Matrix α α ℂ} {ε : ℝ} (σ : Equiv.Perm α)
    (h : Clean (σ.toEmbedding.trans e) S p A ε)
    (ha : ∀ x y, A (σ x) (σ y) = A x y)
    (hs : ∀ ψ, S' ψ → S (ψ ∘ σ)) :
    Clean e S' p A ε := by
  intro ψ hψ
  have hh := h _ (hs _ hψ)
  have hn := ampNorm_encode σ.toEmbedding (ψ ∘ σ)
  rw [encode_reorder] at hn
  rw [residual,encode_trans,← mulVec_mulVec,← mulVec_mulVec,
    commute_reorder _ _ ha,encode_reorder,encode_reorder,← hn] at hh
  exact hh

variable {n m g : ℕ}

def number (D W : Type) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Wires n D W) :=
  Equiv.sumCongr (Equiv.prodCongr π (Equiv.refl _)) (Equiv.refl _)

omit [Fintype W] [DecidableEq W] in
theorem initial_number (e : Record m g ↪ Bits D) (π : Equiv.Perm (Fin n)) :
    (initial n W e).trans (extendBits (number D W π).toEmbedding) =
      (relabel π).toEmbedding.trans (initial n W e) := by
  apply Function.Embedding.ext
  intro x
  funext j
  obtain ⟨i,rfl⟩ := (number D W π).surjective j
  change overwrite (number D W π).toEmbedding (initial n W e x) 0
    ((number D W π).toEmbedding i) = _
  rw [overwrite_inside]
  rcases i with ⟨i,d⟩|w
  · change e (x i) d = e (x (π.symm (π i))) d
    rw [π.symm_apply_apply]
  · rfl

theorem Clean.number {S S' : (Config n m g → ℂ) → Prop}
    {p : Program (Wires n (RecordWires m g) W)} {A : Op n m g} {ε : ℝ}
    (h : Clean (legal n m g W) S p A ε) (π : Equiv.Perm (Fin n))
    (ha : permOp π.symm A = A) (hs : ∀ ψ, S' ψ → S (ψ ∘ relabel π)) :
    Clean (legal n m g W) S' (Program.onWires (Execution.number _ _ π).toEmbedding p) A ε := by
  have hc := h.onWires (Execution.number _ _ π).toEmbedding
  rw [legal,initial_number] at hc
  apply Clean.reorder _ hc _ hs
  intro x y
  exact congrArg (fun B : Op n m g => B x y) ha

theorem AtDepth.number {S S' : (Config n m g → ℂ) → Prop}
    {w d : ℕ} {A : Op n m g} {ε G : ℝ}
    (h : AtDepth S A ε w G d) (π : Equiv.Perm (Fin n))
    (ha : permOp π.symm A = A) (hs : ∀ ψ, S' ψ → S (ψ ∘ relabel π)) :
    AtDepth S' A ε w G d := by
  obtain ⟨p,hp,hg,hd⟩ := h
  exact ⟨_,hp.number π ha hs,by simpa using hg,hd.map _⟩

end CoulombDynamics.Execution
