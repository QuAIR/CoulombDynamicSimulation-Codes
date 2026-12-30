module

public import CoulombDynamics.Endpoints.Segment
public import CoulombDynamics.Endpoints.Stage

/-!
# Joining kinetic, interaction and change-of-frame circuits

In the high-cutoff branch the reverse call is the literal inverse of
the same program. No assumption is made about the actual work bits
between calls.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Matrix Workspace
open scoped Matrix.Norms.L2Operator

variable {n m g b w q d C : ℕ} {S : (Config n m g → ℂ) → Prop} {G ε T : ℝ}
    {p : Parameters}

def freeGates (n m : ℕ) := (n*3*Free.axisCost m : ℕ)

theorem free_implementation (w : ℕ) (S : (Config n m g → ℂ) → Prop)
    (hm : 1 ≤ m) (κ t : ℝ) :
    AtDepth S (evolve (Frame.kinetic (energy κ)) t) 0 w (freeGates n m) (Free.axisCost m) := by
  refine ⟨Code.compile (Free.circuit n g (Fin w) hm (-t*κ)),?_,?_,Free.circuit_depth _ _ _ _ _⟩
  · exact (Free.kinetic_clean n g hm κ t).restrict fun _ _ => trivial
  · simp [freeGates]

theorem append_free {F : ℝ → Op n m g} {t : ℝ} (hS : Sector S) (hF : Flow F)
    (hm : 1 ≤ m) (κ s : ℝ) (h : AtDepth S (ordered F t) ε w G d) :
    AtDepth S (evolve (Frame.kinetic (energy κ)) s * ordered F t) ε w
      (G+freeGates n m) (d+Free.axisCost m) := by
  simpa only [add_zero] using h.chain (free_implementation w S hm κ s)
    (hF.unitary t) (hF.preserves hS t)

def Stage.evolution (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (n m g q : ℕ) : Op n m g :=
  ordered (generator (z.table r h n m g q)) (z.span r h n m q)

theorem high_assembly (r : ScalarSample p T b) (h : 0 < r.beta)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 1 ≤ q) (hS : Sector S)
    (hR : AtDepth S (Stage.rotation.evolution r h n m g q) ε w G d)
    (hC : AtDepth S (Stage.central.evolution r h n m g q) ε w G d) :
    AtDepth S (highSchedule (r.box h) r.table r.kappa (r.scale n m q) q r.time.down)
      (3*ε) w (3*G+freeGates n m) (3*d+Free.axisCost m) := by
  have hr := Stage.rotation.flow r h g hn hm hq
  have hc := Stage.central.flow r h g hn hm hq
  let K : Op n m g := evolve (Frame.kinetic (energy r.kappa)) r.time.down
  have hk : K ∈ unitaryGroup _ ℂ := evolve_unitary (kinetic_hermitian _) _
  have hg := append_free hS hc hm r.kappa r.time.down hC
  have hj := hR.shared_inverse hg (hr.unitary _) ((unitaryGroup _ ℂ).mul_mem hk (hc.unitary _))
    (hr.reverses hS _) (by
      intro ψ hψ
      rw [← mulVec_mulVec]
      exact hS _ (kinetic_exchange _ _) _ (hc.preserves hS _ ψ hψ))
  rw [show ε+ε+ε=3*ε by ring,show G+(G+freeGates n m)+G=3*G+freeGates n m by ring,
    show d+(d+Free.axisCost m)+d=3*d+Free.axisCost m by omega] at hj
  exact hj

theorem assemble (r : ScalarSample p T b)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 1 ≤ q) (hS : Sector S)
    (he : 0 ≤ ε) (hg : 0 ≤ G)
    (h : ∀ h : 0 < r.beta, ∀ z : Stage, z.Used r h n m →
      AtDepth S (z.evolution r h n m g q) ε w G d) :
    AtDepth S (r.schedule q) (3*ε) w (3*G+freeGates n m) (3*d+Free.axisCost m) := by
  unfold ScalarSample.schedule
  split
  next hβ =>
    split
    next hl =>
      exact (append_free hS (Stage.bare.flow r hβ g hn hm hq) hm r.kappa r.time.down
        (h hβ .bare hl)).mono (by linarith) le_rfl (by linarith) (by omega)
    next hh => exact high_assembly r hβ hn hm hq hS (h hβ .rotation hh) (h hβ .central hh)
  next =>
    exact (AtDepth.identity S w).mono (by positivity) le_rfl (by positivity) (Nat.zero_le _)

theorem physical (r : ScalarSample p T b)
    (ha : p.Admissible n C) (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 0 ≤ T)
    (he : 0 < ε) (he' : ε < 1/2)
    (hb : roundingBits C (budgetLog n m T ε) ≤ b)
    (hq : frameOrder C (budgetLog n m T ε) ≤ q) (hS : Sector S)
    (hg : 0 ≤ G)
    (h : ∀ h : 0 < r.beta, ∀ z : Stage, z.Used r h n m →
      AtDepth S (z.evolution r h n m g q) (ε/16) w G d) :
    AtDepth S (lab p T) (3*ε/4) w (3*G+freeGates n m) (3*d+Free.axisCost m) := by
  have hq' : 1 ≤ q := by unfold frameOrder at hq; omega
  have joint := assemble r hn hm hq' hS (by positivity) hg h
  have hc : ‖(r.schedule q : Op n m g) - lab p T‖ ≤ ε/2 := by
    rw [norm_sub_rev,lab]
    exact r.schedule_error ha hn hm ht he (by linarith) hb hq
  exact (joint.change_target hc).mono (by linarith) le_rfl le_rfl le_rfl

end CoulombDynamics.FinalTime
