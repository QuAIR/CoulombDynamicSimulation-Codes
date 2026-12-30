module

public import CoulombDynamics.Uniform.Stream.FinalTime
public import CoulombDynamics.Uniform.Rotation.Stream

/-!
# Finite rotations and a separate allowance for each synthesis
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open CoulombDynamics.Uniform.Rotation

variable {n m g C w d L : ℕ} {p : Parameters} {S : (Config n m g → ℂ) → Prop}
    {A : Op n m g} {q q' : DataProgram n m g w} {T ε G : ℝ} {r : Overhead} {v : Mode}

/-- Resource and correctness certificate for a particular emitted word. -/
def Delivered (S : (Config n m g → ℂ) → Prop) (A : Op n m g) (ε G : ℝ) (d : ℕ)
    (q : DataProgram n m g w) : Prop :=
  (q.length:ℝ) ≤ G ∧ RunsIn q d ∧ Clean (legal n m g (Fin w)) S q A ε ∧
    Native.Certified (legal n m g (Fin w)) S q A ε

theorem deliver (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L)
    (hg : G ≤ 2^gateExponent r L) (hc : Clean (legal n m g (Fin w)) S q A (3*ε/4))
    (hl : (q.length:ℝ) ≤ G) (hd : RunsIn q d)
    (he : Execution.Pointwise (operationError r L) q q') :
    Delivered S A ε G d q' := by
  have h := cumulative_error (r:=r) hi hL (hl.trans hg)
  have h' := (he.clean hc).weaken (show 3*ε/4 + q.length * operationError r L ≤ ε by linarith)
  exact ⟨by rwa [he.length],he.depth hd,h',h'.certified⟩

def FiniteProgram (S : (Config n m g → ℂ) → Prop) (A : Op n m g) (ε : ℝ)
    (w : ℕ) (v : Mode) (p : Parameters) (T : ℝ) (r : Overhead) (L d : ℕ) : Prop :=
  let G := v.scans n * gateBound (r L) n m p T
  let b := operationBits r L+1
  ∃ q : DataProgram n m g w, Program.Printable (r L) q ∧ Correct S A ε G d (r L) q ∧
    Traffic v p T r L q ∧
    ∃ s : List (Rotation.Source (Wires n (RecordWires m g) (Fin w))), s.length = q.length ∧
      s.map interpret = q ∧ (∀ i ∈ s, Admitted (r L) i) ∧
      Synchronized q s (Builder.volume n G) (r L) (Builder.stackPrice r r L)
        (v.scans n * gateBound (Walk.price r r L) n m p T) ∧
      let t := s.map (Rotation.generate b)
      t.length = q.length ∧
      Execution.Pointwise (unitError b) q (run t) ∧ Delivered S A ε G d (run t) ∧
      ∀ u, Execution.Pointwise (unitError b) (run t) u → Delivered S A ε G d u

theorem StreamImplementation.finite
    (h : StreamImplementation S A ε (operationError r L) w v p T r L d)
    (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    FiniteProgram S A ε w v p T r L d := by
  obtain ⟨q,hq,hc,hr,ht,_⟩ := h
  let b := operationBits r L+1
  obtain ⟨s,hs,hvalid,hlock⟩ := synchronized hq ht
  have hl : s.length = q.length := by rw [← hs,List.length_map]
  have he := finite_pointwise hvalid b
  rw [hs,← run_map] at he
  have h₂ : unitError b + unitError b ≤ operationError r L := by
    rw [unitError,operationError]
    unfold b
    rw [pow_succ]
    field_simp
    linarith
  have h₁ := (le_add_of_nonneg_right (unitError_pos _).le).trans h₂
  have hd := fun {q' : DataProgram n m g w} => deliver (q':=q') hi hL
    (gate_exponent hi r hL v) hc hr.1 hr.2.1
  exact ⟨q,hq,hr,ht,s,hl,hs,hvalid,hlock,by simpa using hl,he,hd (he.mono h₁),fun _ hu => hd ((he.trans hu).mono h₂)⟩

end CoulombDynamics.FinalTime
