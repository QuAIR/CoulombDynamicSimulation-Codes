module

public import CoulombDynamics.Returns.Streaming.Join
public import CoulombDynamics.Returns.Robust

/-!
# The same cut markers before and after per-gate approximation
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

variable {n m g w c K : ℕ} {P : Parameters} {b : Picture} {ε δ η G : ℝ} {gaps : List ℝ}

theorem marked_replace {W : Type} (l : Timeline W) (a : Approximation δ) :
    marked (Timeline.replace a l) = (marked l).map (Option.map a.gate) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change (z.gates.map a.gate).map some ++ [none] ++ marked (Timeline.replace a l) =
      (z.gates.map some ++ [none] ++ marked l).map (Option.map a.gate)
    rw [ih,List.map_append,List.map_append,List.map_map,List.map_map]
    rfl

theorem Emit.replace {W : Type} {l : Timeline W} (h : Emit n K G c l) (a : Approximation δ) :
    Emit n K G c (Timeline.replace a l) := by
  obtain ⟨⟨x⟩,⟨y⟩⟩ := h
  exact ⟨⟨(x.map a.gate).cast (Timeline.word_replace _ _).symm⟩,
    ⟨(y.map (Option.map a.gate)).cast (marked_replace _ _).symm⟩⟩

/-- The reserve is shared by the whole list, including every earlier prefix. -/
def Reserved (P : Parameters) (b : Picture) (ε δ : ℝ) (c : ℕ) (l : Run n m g w) : Prop :=
  (∀ z ∈ l, Program.Printable c z.gates) ∧ 0 ≤ δ ∧
    ∃ e : ℝ, CleanReturns (recordCode m g) b P e l ∧ e + l.word.length * δ ≤ ε

def Implements (P : Parameters) (n m g : ℕ) (b : Picture) (ε δ : ℝ) (gaps : List ℝ)
    (w : ℕ) (G : ℝ) (c : ℕ) : Prop :=
  ∃ l : Run n m g w, RunSpec P b ε gaps G l ∧ Reserved P b ε δ c l ∧ Emit n gaps.length G c l ∧
    ∀ a : Approximation δ, RunSpec P b ε gaps G (Timeline.replace a l) ∧
      Emit n gaps.length G c (Timeline.replace a l)

theorem Implements.stable (h : Implements P n m g b ε δ gaps w G c) :
    Stable P n m g b ε δ gaps w G := by
  obtain ⟨l,hl,_,_,ha⟩ := h
  exact ⟨l,hl,fun a => (ha a).1⟩

theorem Implements.achieves (h : Implements P n m g b ε δ gaps w G c) :
    Achieves P n m g b ε gaps w G := h.stable.achieves

theorem Implements.of_count (h : ∃ l : Run n m g w,
      RunSpec P b ε gaps G l ∧ (∀ z ∈ l, Program.Printable c z.gates) ∧ Emit n gaps.length G c l) (hd : 0 ≤ δ)
    (hg : ∀ d : ℕ, (d:ℝ) ≤ G → ε + d*δ ≤ η) :
    Implements P n m g b η δ gaps w G c := by
  obtain ⟨l,⟨hl,hlg,hc,_⟩,hsrc,hx⟩ := h
  have he := hg l.word.length hlg
  have he' : ε ≤ η := (le_add_of_nonneg_right (by positivity)).trans he
  have h₀ : CleanReturns (recordCode m g) b P η l :=
    Timeline.Along.imp hc (fun _ _ hy => hy.weaken he')
  refine ⟨l,⟨hl,hlg,h₀,h₀.reduced,h₀.certified⟩,⟨hsrc,hd,ε,hc,he⟩,hx,fun a => ?_⟩
  have h₁ := hc.replace a hd he
  exact ⟨⟨by simpa,by simpa,h₁,h₁.reduced,h₁.certified⟩,hx.replace _⟩

end CoulombDynamics.Returns.Streaming
