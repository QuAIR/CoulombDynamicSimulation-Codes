module

public import CoulombDynamics.Uniform.Stream.Accounting

/-!
# Final-time gate and dispatch resources

The same polynomial overhead works for the full, paired and direct
scan modes. The direct scan contributes its additional factor of the
electron count. Gate substitution preserves the streaming conclusion.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Execution Model Builder CoulombDynamics.Uniform

variable {n m g C w d L : ℕ} {p : Parameters} {S : (Config n m g → ℂ) → Prop}
    {A : Op n m g} {q : DataProgram n m g w} {T ε δ η : ℝ} {r : Overhead} {v : Mode}

def Traffic (v : Mode) (p : Parameters) (T : ℝ) (r : Overhead) (L : ℕ)
    (q : DataProgram n m g w) :=
  Walk.Streamed q (volume n (v.scans n * gateBound (r L) n m p T))
    (r L) (stackPrice r r L) (v.scans n * gateBound (Walk.price r r L) n m p T)

theorem account_word {α : Type} {a : List α}
    (x : Walk (volume n (v.scans n * gateBound (r L) n m p T)) (r L) (r L) a)
    (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    x.Account (stackPrice r r L) (v.scans n * gateBound (Walk.price r r L) n m p T) := by
  have hn := hi.electrons
  have hl : 1 ≤ L := le_trans (by have := budgetLog_min n m T ε; omega) hL
  refine x.account hl (electron_bits hi r hL) (gate_exponent hi r hL v) ?_
  let X := (v.scans n:ℝ) * n * (1+T*rate n m p)
  have hx : (n:ℝ) ≤ X := by
    have h₁ : (1:ℝ) ≤ v.scans n := by exact_mod_cast (v.scans_bounds hn).1
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ (n:ℝ)) h₁).trans
      (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (mul_nonneg hi.time (rate_nonneg _ _ _))))
  refine (Walk.amortize (L:=L) (f:=r) hn hx (by unfold X gateBound; ring) r).trans_eq ?_
  unfold X gateBound
  ring

theorem Correct.traffic
    (h : Correct S A η (v.scans n * gateBound (r L) n m p T) d (r L) q)
    (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    Traffic v p T r L q := by
  obtain ⟨x⟩ := h.2.2.1
  exact ⟨x,account_word x hi hL⟩

def StreamImplementation (S : (Config n m g → ℂ) → Prop) (A : Op n m g)
    (ε δ : ℝ) (w : ℕ) (v : Mode) (p : Parameters) (T : ℝ) (r : Overhead) (L d : ℕ) :=
  let G := v.scans n * gateBound (r L) n m p T
  ∃ q : DataProgram n m g w, Program.Printable (r L) q ∧
    Clean (legal n m g (Fin w)) S q A (3*ε/4) ∧
    Correct S A ε G d (r L) q ∧ Traffic v p T r L q ∧
    ∀ a : Approximation δ, (q.map a.gate).length = q.length ∧
      Correct S A ε G d (r L) (q.map a.gate) ∧ Traffic v p T r L (q.map a.gate)

theorem Implementation.streamed
    (h : Implementation S A η δ w (v.scans n * gateBound (r L) n m p T) d (r L))
    (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    StreamImplementation S A η δ w v p T r L d := by
  obtain ⟨q,hsrc,hc,hq,hr⟩ := h
  exact ⟨q,hsrc,hc,hq,hq.traffic hi hL,fun a =>
    ⟨(hr a).1,(hr a).2,(hr a).2.traffic hi hL⟩⟩

theorem StreamImplementation.implemented
    (h : StreamImplementation S A η δ w v p T r L d) :
    Implementation S A η δ w (v.scans n * gateBound (r L) n m p T) d (r L) := by
  obtain ⟨q,hsrc,hc,hq,_,hr⟩ := h
  exact ⟨q,hsrc,hc,hq,fun a => ⟨(hr a).1,(hr a).2.1⟩⟩

end CoulombDynamics.FinalTime
