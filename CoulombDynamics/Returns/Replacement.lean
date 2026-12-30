module

public import CoulombDynamics.Execution.Approximation
public import CoulombDynamics.Returns.Construction

/-!
# Synchronous local replacements along an entire return circuit
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model

variable {W : Type} {n m g w : ℕ} {ε δ η : ℝ} {P : Parameters} {b : Picture}

namespace Timeline

def replace (a : Approximation δ) (l : Timeline W) : Timeline W :=
  l.map fun z => ⟨z.gap,z.gates.map a.gate⟩

@[simp] theorem gaps_replace (a : Approximation δ) (l : Timeline W) :
    (replace a l).gaps = l.gaps := by
  simp [gaps,replace,Function.comp_def]

@[simp] theorem elapsed_replace (a : Approximation δ) (l : Timeline W) :
    (replace a l).elapsed = l.elapsed := by simp [elapsed]

@[simp] theorem word_replace (a : Approximation δ) (l : Timeline W) :
    (replace a l).word = l.word.map a.gate := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change z.gates.map a.gate ++ (replace a l).word = _
    rw [ih,word_cons,List.map_append]

theorem split_replace {a : Approximation δ} {l u v : Timeline W} (he : replace a l = u ++ v) :
    ∃ s t, l = s ++ t ∧ u = replace a s := by
  refine ⟨l.take u.length,l.drop u.length,(List.take_append_drop _ _).symm,?_⟩
  unfold replace at he ⊢
  rw [List.map_take,he]
  simp

end Timeline

theorem CleanReturns.replace {l : Run n m g w} (h : CleanReturns (recordCode m g) b P ε l)
    (a : Approximation δ) (hd : 0 ≤ δ) (he : ε + l.word.length * δ ≤ η) :
    CleanReturns (recordCode m g) b P η (l.replace a) := by
  intro u v hu
  obtain ⟨s,t,hs,rfl⟩ := Timeline.split_replace hu
  have hk : (s.word.length:ℝ) ≤ l.word.length := by
    rw [hs,Timeline.word_append,List.length_append]
    exact_mod_cast Nat.le_add_right _ _
  have he' := (add_le_add_right (mul_le_mul_of_nonneg_right hk hd) ε).trans he
  rw [Timeline.elapsed_replace,Timeline.word_replace,List.nil_append]
  have h₁ := h s t hs
  rw [List.nil_append] at h₁
  exact (a.clean h₁).weaken he'

/-- The work budget, the actual prefix, the reduced-state guarantee and the
native owned algorithm certificate all refer to the same timeline. -/
def RunSpec (P : Parameters) (b : Picture) (ε : ℝ) (gaps : List ℝ)
    (G : ℝ) (l : Run n m g w) :=
  l.gaps = gaps ∧ (l.word.length:ℝ) ≤ G ∧ CleanReturns (recordCode m g) b P ε l ∧
  ReturnsAt (recordCode m g) b P ε l ∧
    ∀ u v, l = u ++ v →
      Native.Certified (legal n m g (Fin w)) Alternating u.word (target b P u.elapsed) ε

def Stable (P : Parameters) (n m g : ℕ) (b : Picture) (ε δ : ℝ) (gaps : List ℝ)
    (w : ℕ) (G : ℝ) : Prop :=
  ∃ l : Run n m g w, RunSpec P b ε gaps G l ∧
    ∀ a : Approximation δ, RunSpec P b ε gaps G (l.replace a)

theorem Stable.achieves {G : ℝ} {gaps : List ℝ}
    (h : Stable P n m g b ε δ gaps w G) : Achieves P n m g b ε gaps w G := by
  obtain ⟨l,⟨hl,hg,hc,hr,_⟩,_⟩ := h
  exact ⟨l,hl,hc,hr,hg⟩

theorem Achieves.stable {G : ℝ} {gaps : List ℝ}
    (h : Achieves P n m g b ε gaps w G) (hd : 0 ≤ δ)
    (hg : ∀ d : ℕ, (d:ℝ) ≤ G → ε + d*δ ≤ η) :
    Stable P n m g b η δ gaps w G := by
  obtain ⟨l,hl,hc,_,hlg⟩ := h
  have he := hg l.word.length hlg
  have he' : ε ≤ η := (le_add_of_nonneg_right (by positivity)).trans he
  have h₀ : CleanReturns (recordCode m g) b P η l :=
    Timeline.Along.imp hc (fun _ _ hx => hx.weaken he')
  refine ⟨l,⟨hl,hlg,h₀,h₀.reduced,h₀.certified⟩,fun a => ?_⟩
  have h₁ := hc.replace a hd he
  exact ⟨by simpa,by simpa,h₁,h₁.reduced,h₁.certified⟩

end CoulombDynamics.Returns
