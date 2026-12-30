module

public import CoulombDynamics.Execution.ForLoop

/-!
# Streaming long products and reusing an inverse
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Model Matrix

variable {n m g w d R l r : ℕ} {G ε : ℝ} {S : (Config n m g → ℂ) → Prop}

/-- Long evolutions use one loop. The number of visits is proportional to
the number of intervals, while the stack grows by only one frame. -/
theorem Scheduled.iterate (U V : ℕ → Op n m g) (h₀ : U 0 = 1)
    (hu : ∀ i < R, U i ∈ unitaryGroup _ ℂ)
    (hs : ∀ i < R, ∀ ψ, S ψ → S (U i *ᵥ ψ))
    (hv : ∀ i < R, V i * U i = U (i+1)) (hn : 1 ≤ n) (hl : R*n ≤ l)
    (hp : ∀ i < R, Scheduled S (V i) ε w G d n r) :
    Scheduled S (U R) (R*ε) w (R*G) (R*d) l (2*r+1) := by
  obtain ⟨p,hsrc,hx,hc,hg,hd⟩ := sequence U V h₀ hu hs hv hp
  have h₁ : R ≤ l := (Nat.le_mul_of_pos_right _ hn).trans hl
  have h₂ : ∑ _ : Fin R, n ≤ 1*l := by simpa using hl
  refine ⟨_,hc,hg,hd,.flatMap _ (fun i => (hsrc i).mono (by omega)),⟨?_⟩⟩
  exact (Uniform.Walk.variableRows (u:=fun _ : Fin R => n)
    (fun i => (hx i).some) h₁ h₂).mono le_rfl le_rfl (by omega)

theorem Scheduled.shared_inverse {A B : Op n m g} {G' δ : ℝ} {d' r' : ℕ}
    (h : Scheduled S A ε w G d l r) (k : Scheduled S B δ w G' d' l r')
    (ha : A ∈ unitaryGroup _ ℂ) (hb : B ∈ unitaryGroup _ ℂ)
    (ha' : ∀ ψ, S ψ → S (Aᴴ *ᵥ ψ)) (hb' : ∀ ψ, S ψ → S (B *ᵥ ψ)) :
    Scheduled S (A * B * Aᴴ) (ε+δ+ε) w (G+G'+G) (d+d'+d) l (r+r'+1+r+1) := by
  obtain ⟨p,hp,hg,hd,ha₀,⟨x⟩⟩ := h
  obtain ⟨q,hq,hg',hd',hb₀,⟨y⟩⟩ := k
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
  refine ⟨Program.inverse p ++ q ++ p,?_,?_,(hd.inverse.serial hd').serial hd,
    ((ha₀.inverse.mono (by omega)).append (hb₀.mono (by omega))).append (ha₀.mono (by omega)),
    ⟨((x.inverse.append y).append x).mono le_rfl le_rfl (by omega)⟩⟩
  · rw [mul_assoc]
    exact hfi.append hp hc hs
  · simp only [List.length_append,Program.length_inverse,Nat.cast_add]
    exact add_le_add (add_le_add hg hg') hg

end CoulombDynamics.Execution
