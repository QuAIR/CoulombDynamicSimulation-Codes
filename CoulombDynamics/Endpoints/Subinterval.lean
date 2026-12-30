module

public import CoulombDynamics.Endpoints.Segment

/-!
# Subdividing a short interval while retaining the same sector
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Matrix Leaf

variable {i R Q w n m g d x : ℕ} {F : ℝ → Op n m g} {t u δ G ε : ℝ}
    {S : (Config n m g → ℂ) → Prop}

theorem subinterval_height (hu : Height w u) (hd : Height w δ)
    (hr : R ≤ 2^Q) (hi : i ≤ R) :
    Height (2*w+2*Q+3) (u+i*(δ/R)) ∧ Height (2*w+2*Q+3) (δ/R) := by
  have h := hd.div (.of_nat _ hr)
  have hh := hu.add ((Height.of_nat _ (hi.trans hr)).mul h)
  exact ⟨hh.mono (by omega),h.mono (by omega)⟩

theorem subinterval (h : Interval t u δ) (hi : i < R) :
    Interval t (u+i*(δ/R)) (δ/R) := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have h₁ := h.span
  have h₂ : 0 ≤ δ/R := by positivity
  have h₃ : ((i:ℝ)+1)*(δ/R) ≤ δ := by
    apply (mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ R by exact_mod_cast hi) h₂).trans_eq
    exact mul_div_cancel₀ _ (by linarith : (R:ℝ) ≠ 0)
  refine ⟨add_nonneg h.left (by positivity),h₂,?_,(div_le_self h₁ hr).trans h.short⟩
  rw [add_mul,one_mul] at h₃
  exact (add_assoc _ _ _).le.trans ((add_le_add_right h₃ _).trans h.right)

theorem Flow.affine (h : Flow F) (u δ : ℝ) : Flow (Leaf.affine F u δ) where
  continuous := affine_continuous h.continuous _ _
  skew := affine_skew h.skew _ _
  exchange π t := by
    change δ • permOp π (F (u+δ*t)) = δ • F (u+δ*t)
    rw [h.exchange]

theorem simulate_parts (hF : Flow F) (hS : Sector S) (hR : 0 < R)
    (hp : ∀ i : ℕ, i < R → AtDepth S
      (ordered (affine F (u+i*(δ/R)) (δ/R)) 1) ε x G d) :
    AtDepth S (ordered (affine F u δ) 1) (R*ε) x (R*G) (R*d) := by
  let U (i : ℕ) := ordered (affine F u δ) ((i:ℝ)/R)
  let V (i : ℕ) := ordered (affine F (u+i*(δ/R)) (δ/R)) 1
  have h := hF.affine u δ
  have h₁ : U R = ordered (affine F u δ) 1 := by
    simp only [U, div_self (by exact_mod_cast hR.ne' : (R:ℝ) ≠ 0)]
  rw [← h₁]
  refine AtDepth.iterate U V (by simp [U]) (fun _ _ => h.unitary _)
    (fun _ _ => h.preserves hS _) ?_ hp
  intro i _
  dsimp only [U,V]
  rw [affine_ordered hF.continuous hF.skew u δ]
  dsimp only
  rw [show u+δ*(i/R) = u+i*(δ/R) by ring, ← Matrix.mul_assoc,
    affine_step hF.continuous hF.skew,Nat.cast_succ]
  congr 2
  ring

end CoulombDynamics.FinalTime
