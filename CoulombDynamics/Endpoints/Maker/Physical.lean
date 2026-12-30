module

public import CoulombDynamics.Endpoints.Maker.Assembly

/-!
# Selecting the frame by cross multiplication on bounded integers
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform Matrix Workspace Builder

open scoped Matrix.Norms.L2Operator

variable {n m g b w q d C l y : ℕ} {S : (Config n m g → ℂ) → Prop} {G ε T : ℝ}
    {p : Parameters}

def assemble (r : ScalarSample p T b)
    (hl' : n ≤ l) (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 1 ≤ q) (hS : Sector S)
    (hp : (phase r).Fits (4*b+5))
    (he : 0 ≤ ε) (hg : 0 ≤ G)
    (h : ∀ h : 0 < r.beta, ∀ z : Stage, z.Used r h n m →
      Execution.MarkedBuilt S (z.evolution r h n m g q) ε w G d l y) :
    Execution.MarkedBuilt S (r.schedule q) (3*ε) w (3*G+freeGates n m) (3*d+Free.axisCost m) l (work y m b) := by
  if h₀ : 0 < (lower r.inverse).num then
    have hβ := (positive_beta r).mp h₀
    if h₁ : (m:ℤ)*(lower r.inverse).num ≤ (n:ℤ)*(lower r.inverse).den then
      have hl := (small_cutoff r hβ m n).mp h₁
      let t := append_free hS (Stage.bare.flow r hβ g hn hm hq) hl' hm r.kappa r.time.down
        (phase r) hp (phase_value r) (h hβ .bare hl)
      exact (t.mapTarget (by rw [ScalarSample.schedule,dite_eq_left hβ,ite_eq_left hl]; rfl)).mono
        (by linarith) le_rfl (by linarith) (by omega) le_rfl (by unfold work; omega)
    else
      have hh := mt (small_cutoff r hβ m n).mpr h₁
      exact (high_assembly r hβ hl' hn hm hq hS hp
        (h hβ .rotation hh) (h hβ .central hh)).mapTarget
          (by rw [ScalarSample.schedule,dite_eq_left hβ,ite_eq_right hh])
  else
    have hβ := mt (positive_beta r).mpr h₀
    exact ((Execution.MarkedBuilt.identity S w l).mapTarget
      (by rw [ScalarSample.schedule,dite_eq_right hβ])).mono (by positivity) le_rfl
        (by positivity) (Nat.zero_le _) le_rfl (by unfold work; omega)

def physical (r : ScalarSample p T b)
    (hl' : n ≤ l) (ha : p.Admissible n C) (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 0 ≤ T)
    (he : 0 < ε) (he' : ε < 1/2)
    (hb : roundingBits C (budgetLog n m T ε) ≤ b)
    (hq : frameOrder C (budgetLog n m T ε) ≤ q) (hS : Sector S)
    (hg : 0 ≤ G)
    (h : ∀ h : 0 < r.beta, ∀ z : Stage, z.Used r h n m →
      Execution.MarkedBuilt S (z.evolution r h n m g q) (ε/16) w G d l y) :
    Execution.MarkedBuilt S (lab p T) (3*ε/4) w (3*G+freeGates n m) (3*d+Free.axisCost m) l (work y m b) := by
  have hq' : 1 ≤ q := by unfold frameOrder at hq; omega
  have hL : budgetLog n m T ε ≤ b := by unfold roundingBits at hb; omega
  have ht' : T ≤ (2:ℝ)^b := by
    have h₁ := (scale_bounds hn hm ht he (by linarith : ε ≤ 1)).2.2.1
    exact (show T ≤ (2:ℝ)^budgetLog n m T ε by linarith).trans
      (pow_le_pow_right₀ (by norm_num) hL)
  have hp := phase_fits r ht ht'
  let joint := assemble r hl' hn hm hq' hS hp (by positivity) hg h
  have hc : ‖(r.schedule q : Op n m g) - lab p T‖ ≤ ε/2 := by
    rw [norm_sub_rev,lab]
    exact r.schedule_error ha hn hm ht he (by linarith) hb hq
  exact (joint.change_target hc).mono (by linarith) le_rfl le_rfl le_rfl le_rfl le_rfl

end CoulombDynamics.FinalTime.Maker
