module

public import CoulombDynamics.Execution.Registers

/-!
# Relocating clean circuits and reusing larger workspaces

The injection can rename every wire. A spectator starts at zero and
remains at zero, even when the simulated circuit leaves residual garbage.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix Fermion

variable {α : Type} {D U W : Type} {n m g : ℕ}

def extendBits (j : U ↪ W) : Bits U ↪ Bits W where
  toFun y := overwrite j y 0
  inj' := fun y z h => by
    funext i
    simpa using congrFun h (j i)

@[simp] theorem extendBits_comp (j : U ↪ W) (x : Bits U) : extendBits j x ∘ j = x :=
  overwrite_comp _ _ _

@[simp] theorem rest_extendBits (j : U ↪ W) (x : Bits U) :
    rest j (extendBits j x) = 0 := rest_overwrite _ _ _

theorem extendBits_mem (j : U ↪ W) (x : Bits W) :
    x ∈ Set.range (extendBits j) ↔ rest j x = 0 := by
  refine ⟨?_,fun h => ⟨x ∘ j,?_⟩⟩
  · rintro ⟨y,rfl⟩
    exact rest_extendBits _ _
  · exact bits_ext j (extendBits_comp _ _) ((rest_extendBits j _).trans h.symm)

def moreWork (n : ℕ) (D : Type) (j : U ↪ W) : Wires n D U ↪ Wires n D W :=
  Function.Embedding.sumMap (Function.Embedding.refl _) j

theorem initial_moreWork (n : ℕ) (e : α ↪ Bits D) (j : U ↪ W) :
    (initial n U e).trans (extendBits (moreWork n D j)) = initial n W e := by
  apply Function.Embedding.ext
  intro x
  apply bits_ext (moreWork n D j)
  · rw [Function.Embedding.trans_apply, extendBits_comp]
    funext i
    cases i <;> rfl
  · rw [Function.Embedding.trans_apply, rest_extendBits]
    funext i
    obtain ⟨d,h⟩ := i
    rcases d with d|w
    · exact False.elim (h ⟨.inl d,rfl⟩)
    · rfl

variable [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

theorem place_encode (j : U ↪ W) (A : Operator U) :
    place j A * encode (extendBits j) = encode (extendBits j) * A := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  simp only [encode_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  change place j A x (extendBits j y) = (encode (extendBits j) *ᵥ (fun u => A u y)) x
  by_cases h : x ∈ Set.range (extendBits j)
  · obtain ⟨z,rfl⟩ := h
    rw [encode_on, place_apply]
    simp
  · rw [encode_off _ _ h, place_apply, rest_extendBits,
      ite_eq_right (mt (extendBits_mem j x).mpr h), mul_zero]

variable [Fintype α] {e : α ↪ Bits U} {S : (α → ℂ) → Prop}
  {p : Program U} {A : Matrix α α ℂ} {ε : ℝ}

theorem residual_onWires (j : U ↪ W) (ψ : α → ℂ) :
    residual (e.trans (extendBits j)) (Program.onWires j p) A ψ =
      encode (extendBits j) *ᵥ residual e p A ψ := by
  unfold residual
  rw [Program.eval_onWires, encode_trans, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_sub, mulVec_mulVec, place_encode, ← mulVec_mulVec]

theorem Clean.onWires (h : Clean e S p A ε) (j : U ↪ W) :
    Clean (e.trans (extendBits j)) S (Program.onWires j p) A ε := by
  intro ψ hψ
  rw [residual_onWires, ampNorm_encode]
  exact h ψ hψ

variable [Fintype D] [DecidableEq D]

theorem Clean.more {e : α ↪ Bits D}
    {S : ((Fin n → α) → ℂ) → Prop} {A : Matrix (Fin n → α) (Fin n → α) ℂ}
    {p : Program (Wires n D U)}
    (h : Clean (initial n U e) S p A ε) (j : U ↪ W) :
    Clean (initial n W e) S (Program.onWires (moreWork n D j) p) A ε := by
  have r := h.onWires (moreWork n D j)
  rwa [initial_moreWork] at r

end CoulombDynamics.Execution
