module

public import CoulombDynamics.Returns.Streaming.Edits
public import CoulombDynamics.Uniform.Rotation.Encoding

/-!
# Two-stage finite encoding with a joint error bound at every cut
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

open CoulombDynamics.Frame CoulombDynamics.Uniform.Rotation

variable {W : Type} [Fintype W] [DecidableEq W] {a n m g w c : ℕ}
  {δ ε G : ℝ} {P : Parameters} {b : Picture} {gaps : List ℝ}

/-- Only the physical gate lists require a finite encoding. The mathematical
times are used in the specification of the outputs, never on quantum wires. -/
def Encoded (a c : ℕ) (l : Timeline W) : Prop :=
  ∀ z ∈ l, ∃ s : List (Source W), (∀ i ∈ s, i.2.price ≤ 4*c+8) ∧
    run (s.map (generate a)) = z.gates

theorem encode_timeline (a : ℕ) (l : Timeline W) (h : ∀ z ∈ l, Program.Printable c z.gates) :
    ∃ k, Encoded a c k ∧ Edits (unitError a) l k := by
  induction l with
  | nil => exact ⟨[],by simp [Encoded],.nil⟩
  | cons z l ih =>
    obtain ⟨s,_,hs,ht⟩ := integer_tape (h z List.mem_cons_self)
    obtain ⟨k,hk,he⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    refine ⟨⟨z.gap,run (s.map (generate a))⟩::k,?_,.cons z.gap (ht a) he⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨s,hs,rfl⟩
    exact hk u hu

variable {l k : Run n m g w}

theorem Reserved.adjust (h : Reserved P b ε δ c l) (he : Edits δ l k) :
    CleanReturns (recordCode m g) b P ε k := by
  obtain ⟨_,hd,e,hc,hl⟩ := h
  intro u v hu
  rw [hu] at he
  obtain ⟨x,y,hxy,hx⟩ := he.split
  have hk : (x.word.length:ℝ) ≤ l.word.length := by
    rw [hxy,Timeline.word_append,List.length_append]
    exact_mod_cast Nat.le_add_right _ _
  have he' := (add_le_add_right (mul_le_mul_of_nonneg_right hk hd) e).trans hl
  have h₁ := hc x y hxy
  rw [List.nil_append] at h₁
  rw [Timeline.elapsed,hx.gaps,List.nil_append]
  exact (hx.word.clean h₁).weaken he'

theorem Reserved.correct (h : Reserved P b ε δ c l) (hr : RunSpec P b ε gaps G l)
    (he : Edits δ l k) : RunSpec P b ε gaps G k := by
  have hc := h.adjust he
  exact ⟨he.gaps.trans hr.1,by rw [he.word.length]; exact hr.2.1,hc,hc.reduced,hc.certified⟩

theorem Reserved.encode (h : Reserved P b ε (unitError a) c l) (hr : RunSpec P b ε gaps G l) :
    ∃ k : Run n m g w, Encoded (a+1) c k ∧ Edits (unitError (a+1)) l k ∧
      RunSpec P b ε gaps G k ∧
      ∀ u, Edits (unitError (a+1)) k u → RunSpec P b ε gaps G u := by
  obtain ⟨k,hk,he⟩ := encode_timeline (a+1) l h.1
  have h₂ : unitError (a+1) + unitError (a+1) ≤ unitError a := by
    rw [unitError,unitError,pow_succ]
    field_simp
    linarith
  have h₁ := (le_add_of_nonneg_right (unitError_pos _).le).trans h₂
  exact ⟨k,hk,he,h.correct hr (he.mono h₁),
    fun _ hu => h.correct hr ((he.trans hu).mono h₂)⟩

end CoulombDynamics.Returns.Streaming
