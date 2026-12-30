module

public import CoulombDynamics.Endpoints.Builder.Certificate
public import CoulombDynamics.Returns.Routine
public import CoulombDynamics.Workspace.PrintPhase

/-!
# Streaming each interval in the original registers
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

open Workspace

variable {n m g w C L c : ℕ} {P : Parameters} {T t h δ G : ℝ} {r : Overhead}

/-- A subroutine whose traversal volume is charged to this interval alone. -/
def Chunk (S : (Config n m g → ℂ) → Prop) (A : Op n m g) (ε : ℝ)
    (w : ℕ) (G : ℝ) (c : ℕ) : Prop :=
  ∃ p : DataProgram n m g w, Clean (legal n m g (Fin w)) S p A ε ∧
    (p.length:ℝ) ≤ G ∧ Program.Printable c p ∧ Nonempty (Uniform.Walk (volume n G) c c p)

theorem Chunk.mono {S : (Config n m g → ℂ) → Prop} {A : Op n m g} {G' : ℝ} {c' : ℕ}
    (h : Chunk S A δ w G c) (hg : G ≤ G') (hc : c ≤ c') : Chunk S A δ w G' c' := by
  obtain ⟨p,hp,hl,hsrc,⟨x⟩⟩ := h
  exact ⟨p,hp,hl.trans hg,hsrc.mono hc,⟨x.mono (volume_mono _ hg) hc hc⟩⟩

theorem free_printable (n g w : ℕ) (hm : 1 ≤ m)
    (a : Frame.DyadicSample (L+7) t) (f : Frame.DyadicSample (L+7) (Frame.physicalPrefactor P))
    (ht : 1+|t| ≤ (2:ℝ)^L) :
    Program.Printable (4*Free.axisCost m+(4*L+25))
      (Code.compile (Free.circuit n g (Fin w) hm (gridValue ((L+7)+(L+7)) (Free.code a f)))) := by
  have ha : Uniform.Height (L+(L+7)+(L+7)+5)
      (gridValue ((L+7)+(L+7)) (Free.code a f)) := by
    refine ⟨Free.code a f,2^((L+7)+(L+7)),by positivity,Free.code_size a f ht,
      Nat.pow_le_pow_right (by decide) (by omega),?_⟩
    simp [gridValue]
  exact (Free.circuit_printable n g (Fin w) hm ha).compile.mono (by unfold Free.axisCost; omega)

theorem free_call (P : Parameters) (g w : ℕ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : |t| ≤ T)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hL : budgetLog n m T δ ≤ L) (s : Uniform.Supply P t) :
    ∃ p : DataProgram n m g w,
      Clean (legal n m g (Fin w)) (fun _ => True) p (free P t) δ ∧
      p.length = n*3*Free.axisCost m ∧ Program.Printable (4*Free.axisCost m+(4*L+25)) p ∧
        Nonempty (Uniform.Walk n (freeWork m) (freeWork m) p) := by
  let a := s.time (L+7)
  let f := (s.sample (L+7)).prefactor
  have hT := (scale_bounds hn hm ((abs_nonneg _).trans ht) hd hd').2.2.1
  have h₁ : 1+|t| ≤ (2:ℝ)^L :=
    (show 1+|t| ≤ 1+T by linarith).trans (hT.trans (pow_le_pow_right₀ (by norm_num) hL))
  refine ⟨_,Free.rounded_clean g a f hn hm ht hd hd' (by omega),?_,
    free_printable n g w hm a f h₁,⟨?_⟩⟩
  · rw [Code.length_compile,Free.circuit_length]
  let θ := gridValue ((L+7)+(L+7)) (Free.code a f)
  let x := Uniform.Walk.scan (r:=Free.axisCost m) (n*3)
    (fun i : Free.Axes n => Code.onWires (Free.wire m g (Fin w) i)
      (centeredSquare (Free.first hm) θ m))
    (fun _ => by simp [Free.axisCost]) (by simp [Free.Axes])
  exact (x.scale (show n*3 ≤ 3*n by omega)).compile.mono le_rfl le_rfl
    (by unfold freeWork; omega)

theorem laboratory (hs : FermionFamily g C r)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C) (hh : 0 ≤ h) (hh' : h ≤ T)
    (hd : 0 < δ) (hd' : δ < 1/2) (hL : budgetLog n m T δ ≤ L) :
    Chunk Alternating (lab P h : Op n m g) δ (r L) (gateBound (r L) n m P h) (r L) := by
  have he := r.monotone ((log_mono n m hh hh' hd le_rfl).trans hL)
  obtain ⟨p,hp,hg,_,hx⟩ := (hs n m P h δ ⟨ha,hn,hm,hh,hd,hd'⟩).mono hh he
  exact ⟨p,hp.weaken (by linarith),hg,hx⟩

end CoulombDynamics.Returns.Streaming
