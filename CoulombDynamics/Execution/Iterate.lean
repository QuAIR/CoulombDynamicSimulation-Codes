module

public import CoulombDynamics.Execution.Chain

/-!
# Assembling all equal subintervals with one fixed workspace

Only ideal prefixes must preserve the input promise. No measurement,
reset, or projection is applied between successive programs.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Model Matrix

variable {n m g w d R : ℕ} {G ε : ℝ} {S : (Config n m g → ℂ) → Prop}

theorem AtDepth.iterate (U : ℕ → Op n m g) (V : ℕ → Op n m g) (h₀ : U 0 = 1)
    (hu : ∀ i < R, U i ∈ unitaryGroup _ ℂ)
    (hs : ∀ i < R, ∀ ψ, S ψ → S (U i *ᵥ ψ))
    (hv : ∀ i < R, V i * U i = U (i+1))
    (hp : ∀ i < R, AtDepth S (V i) ε w G d) :
    AtDepth S (U R) (R*ε) w (R*G) (R*d) := by
  suffices ∀ j, j ≤ R → AtDepth S (U j) (j*ε) w (j*G) (j*d) from this _ le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    rw [h₀,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    exact AtDepth.identity _ _
  | succ j ih =>
    intro hj
    have hj' : j < R := hj
    have hi := (ih hj'.le).chain (hp j hj') (hu j hj') (hs j hj')
    rw [hv j hj'] at hi
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,Nat.succ_mul]
    exact hi

theorem AtDepth.shared_inverse {A B : Op n m g} {G' δ : ℝ} {d' : ℕ}
    (h : AtDepth S A ε w G d) (k : AtDepth S B δ w G' d')
    (ha : A ∈ unitaryGroup _ ℂ) (hb : B ∈ unitaryGroup _ ℂ)
    (ha' : ∀ ψ, S ψ → S (Aᴴ *ᵥ ψ)) (hb' : ∀ ψ, S ψ → S (B *ᵥ ψ)) :
    AtDepth S (A * B * Aᴴ) (ε+δ+ε) w (G+G'+G) (d+d'+d) := by
  obtain ⟨p,hp,hg,hd⟩ := h
  obtain ⟨q,hq,hg',hd'⟩ := k
  have hi : Aᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change Aᴴ * Aᴴᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact ha.1
  have hfi := (hp.inverse ha ha').append hq hi ha'
  have hc : B * Aᴴ ∈ unitaryGroup _ ℂ := (unitaryGroup _ ℂ).mul_mem hb hi
  have hs : ∀ ψ, S ψ → S ((B * Aᴴ) *ᵥ ψ) := by
    intro ψ hψ
    rw [← mulVec_mulVec]
    exact hb' _ (ha' ψ hψ)
  refine ⟨Program.inverse p ++ q ++ p,?_,?_,(hd.inverse.serial hd').serial hd⟩
  · rw [mul_assoc]
    exact hfi.append hp hc hs
  · simp only [List.length_append,Program.length_inverse,Nat.cast_add]
    exact add_le_add (add_le_add hg hg') hg

end CoulombDynamics.Execution
