module

public import CoulombDynamics.Endpoints.TreeParameters
public import CoulombDynamics.Partition.Restore

/-!
# The root table with a physical time offset
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Full

open Model Execution CoulombDynamics.Frame

open CoulombDynamics.Partition CoulombDynamics.Partition.ColorWord Matrix
open scoped Matrix.Norms.L2Operator

variable {n m g q N Q w : ℕ} {σ : Type} {ξ t u δ : ℝ}
    {F : GeneratorTable n m g σ}

def shiftTable (F : GeneratorTable n m g σ) (u : ℝ) : Table (Label n σ) (Config n m g) :=
  nonemptyTable (fun s t => F s (u+t))

theorem smooth (h : Dense (2*N) q ξ t F) (u : ℝ) : Smooth (shiftTable F u) := by
  constructor
  · intro s
    exact (h.continuous s.val).comp (continuous_const.add continuous_id)
  exact fun s v => h.skew _ _

theorem recorded (h : Dense (2*N) q ξ t F) (u : ℝ) :
    Recorded (site σ) (shiftTable F u) := fun _ _ => h.supported _ _

theorem root_bounded (h : Dense (2*N) q ξ t F) (hξ : 0 ≤ ξ)
    (hu : Leaf.Interval t u δ) (j : Fin N ↪ Label n σ) :
    Bounded (2*N) (q+1) ξ δ (roster j 1 (shiftTable F u)) := by
  have he (s : Partition.Edge (Fin N)) (v : ℝ) :
      roster j 1 (shiftTable F u) s v = F (s.val.map j) (u+v) := by
    simp [roster, shiftTable, nonemptyTable,mapEdge]
  constructor
  · intro s
    rw [funext (he s)]
    exact ((h.continuous _).comp (continuous_const.add continuous_id)).continuousOn
  · intro s v hv
    rw [he, envelope]
    by_cases hz : F (s.val.map j) (u+v) = 0
    · rw [hz,norm_zero]
      positivity
    have ht := h.norm (h.size _ _ hz).1 (show u+v ∈ Set.Icc (0:ℝ) t from
      ⟨add_nonneg hu.left hv.1,(add_le_add_right hv.2 _).trans hu.right⟩)
    simpa only [Finset.card_map] using ht
  intro s v _ hz
  rw [he] at hz
  simpa only [Finset.card_map] using (h.size _ _ hz).2

def root {V : Type} (j : Fin N ≃ V) : Window.Span V := ⟨N,1,one_pos,j.toEmbedding⟩

theorem root_slots {V : Type} (j : Fin N ≃ V) : (root j).slots N = 2*N := Nat.div_one _

theorem valid {D : Window.System n m g N w σ (Label n σ)}
    (j : Fin N ≃ Label n σ) (hN : 1 ≤ N) (h : Dense (2*N) q ξ t F) (hξ : 0 ≤ ξ)
    (hu : Leaf.Interval t u δ) (hd : D.G = shiftTable F u) (Q : ℕ) :
    D.Valid (root j) Q (q+1) ξ δ := by
  constructor
  · exact hN
  · rw [root_slots]
    exact Nat.le_mul_of_pos_left _ (by decide)
  · simp only [root,Window.Span.nominal,Nat.cast_one,div_one,Load.cap]
    exact le_add_of_nonneg_right (by positivity)
  rw [hd,root_slots]
  exact root_bounded h hξ hu j.toEmbedding

end CoulombDynamics.FinalTime.Full
