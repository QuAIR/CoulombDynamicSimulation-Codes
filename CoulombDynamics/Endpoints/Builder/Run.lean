module

public import CoulombDynamics.Execution.RepeatLong
public import CoulombDynamics.Endpoints.Generated

/-!
# Streaming an ordered flow without storing its time mesh
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Builder

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform Matrix Leaf

variable {n m g d k w a b r l : ℕ} {t ε G : ℝ}
    {S : (Config n m g → ℂ) → Prop} {F : ℝ → Op n m g}

def partBits (a b : ℕ) := b+a+2+(a+(b+a+2))

/-- Clock arguments can be checked just on a fixed set of rational
inputs. The mesh does not depend on the evolving quantum state. -/
def Steps (S : (Config n m g → ℂ) → Prop) (F : ℝ → Op n m g)
    (t : ℝ) (k bits : ℕ) (ε : ℝ) (w : ℕ) (G : ℝ) (d r : ℕ) : Prop :=
  ∀ u δ : ℝ, Interval t u δ → δ ≤ 1/(k:ℝ) →
    Height bits u → Height bits δ →
    Scheduled S (ordered (affine F u δ) 1) ε w G d n r

theorem Steps.run (hS : Sector S) (hF : Flow F) (ht : 0 ≤ t)
    (hk : 0 < k) (h₁ : Height a t) (h₂ : k ≤ 2^b)
    (h : Steps S F t k (partBits a b) ε w G d r)
    (hn : 1 ≤ n) (hl : subdivisions k t*n ≤ l) :
    Scheduled S (ordered F t) (subdivisions k t * ε) w (subdivisions k t * G)
      (subdivisions k t * d) l (2*r+1) := by
  let δ := spacing k t
  let U := fun i : ℕ => ordered F (i*δ)
  let V := fun i : ℕ => ordered (affine F (i*δ) δ) 1
  have hu : U (subdivisions k t) = ordered F t := by simp only [U,δ,spacing_total]
  rw [← hu]
  apply Scheduled.iterate U V (by simp [U]) (fun _ _ => hF.unitary _)
    (fun i _ => hF.preserves hS (i*δ))
  · intro i _
    rw [show V i = ordered (affine F (i*δ) δ) 1 from rfl,show U i = ordered F (i*δ) from rfl,
      affine_step hF.continuous hF.skew]
    simp only [U,Nat.cast_succ,add_mul,one_mul]
  · exact hn
  · exact hl
  · intro i hi
    exact h _ _ (part_interval hk ht hi) (subdivisions_below hk t)
      (height_endpoint ht h₁ h₂ hi.le)
      ((height_spacing ht h₁ h₂).mono (Nat.le_add_left _ _))

theorem Steps.finish {ε' G' : ℝ} {d' : ℕ} (hS : Sector S) (hF : Flow F) (ht : 0 ≤ t)
    (hk : 0 < k) (h₁ : Height a t) (h₂ : k ≤ 2^b)
    (h : Steps S F t k (partBits a b) ε w G d r)
    (hn : 1 ≤ n) (hl : subdivisions k t*n ≤ l)
    (he : subdivisions k t * ε ≤ ε') (hg : subdivisions k t * G ≤ G')
    (hd : subdivisions k t * d ≤ d') : Scheduled S (ordered F t) ε' w G' d' l (2*r+1) :=
  (h.run hS hF ht hk h₁ h₂ hn hl).mono he le_rfl hg hd le_rfl le_rfl

end CoulombDynamics.FinalTime.Builder
