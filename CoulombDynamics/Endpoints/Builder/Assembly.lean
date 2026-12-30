module

public import CoulombDynamics.Endpoints.Assembly
public import CoulombDynamics.Endpoints.Builder.Run
public import CoulombDynamics.Uniform.Stream.Pass
public import CoulombDynamics.Workspace.PrintPhase
public import CoulombDynamics.Uniform.Physical

/-!
# Assembling streamed frame changes and free evolution
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Builder

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform Matrix Workspace

open scoped Matrix.Norms.L2Operator

variable {n m g b w q d C l y : ℕ} {S : (Config n m g → ℂ) → Prop} {G ε T : ℝ}
    {p : Parameters}

def freeWork (m : ℕ) := 4*(Free.axisCost m+2)

def work (y m b : ℕ) := 3*y+freeWork m+3+(4*b+5)

theorem free_implementation (w : ℕ) (S : (Config n m g → ℂ) → Prop)
    (hl : n ≤ l) (hm : 1 ≤ m) (κ t : ℝ) (hp : Height (4*b+5) (-t*κ)) :
    Scheduled S (evolve (Frame.kinetic (energy κ)) t) 0 w (freeGates n m) (Free.axisCost m) l (freeWork m+(4*b+5)) := by
  refine ⟨Code.compile (Free.circuit n g (Fin w) hm (-t*κ)),?_,?_,Free.circuit_depth _ _ _ _ _,
    (Free.circuit_printable n g (Fin w) hm hp).compile.mono (by unfold freeWork Free.axisCost; omega),
    ⟨?_⟩⟩
  · exact (Free.kinetic_clean n g hm κ t).restrict fun _ _ => trivial
  · simp [freeGates]
  · let x := Uniform.Walk.scan (r:=Free.axisCost m) (n*3)
      (fun a : Free.Axes n => Code.onWires (Free.wire m g (Fin w) a)
        (centeredSquare (Free.first hm) (-t*κ) m))
      (fun _ => by simp [Free.axisCost]) (by simp [Free.Axes])
    have he : n*3 ≤ 3*l := by omega
    exact (x.scale he).compile.mono le_rfl (Nat.le_add_right _ _) (by unfold freeWork; omega)

theorem append_free {F : ℝ → Op n m g} {t : ℝ} (hS : Sector S) (hF : Flow F)
    (hl : n ≤ l) (hm : 1 ≤ m) (κ s : ℝ) (hp : Height (4*b+5) (-s*κ))
    (h : Scheduled S (ordered F t) ε w G d l y) :
    Scheduled S (evolve (Frame.kinetic (energy κ)) s * ordered F t) ε w
      (G+freeGates n m) (d+Free.axisCost m) l (y+(freeWork m+(4*b+5))+1) := by
  simpa only [add_zero] using h.chain (free_implementation w S hl hm κ s hp)
    (hF.unitary t) (hF.preserves hS t)

theorem high_assembly (r : ScalarSample p T b) (h : 0 < r.beta)
    (hl' : n ≤ l) (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 1 ≤ q) (hS : Sector S)
    (hp : Height (4*b+5) (-r.time.down*r.kappa))
    (hR : Scheduled S (Stage.rotation.evolution r h n m g q) ε w G d l y)
    (hC : Scheduled S (Stage.central.evolution r h n m g q) ε w G d l y) :
    Scheduled S (highSchedule (r.box h) r.table r.kappa (r.scale n m q) q r.time.down)
      (3*ε) w (3*G+freeGates n m) (3*d+Free.axisCost m) l (work y m b) := by
  have hr := Stage.rotation.flow r h g hn hm hq
  have hc := Stage.central.flow r h g hn hm hq
  let K : Op n m g := evolve (Frame.kinetic (energy r.kappa)) r.time.down
  have hk : K ∈ unitaryGroup _ ℂ := evolve_unitary (kinetic_hermitian _) _
  have hg := append_free hS hc hl' hm r.kappa r.time.down hp hC
  have hj := hR.shared_inverse hg (hr.unitary _) ((unitaryGroup _ ℂ).mul_mem hk (hc.unitary _))
    (hr.reverses hS _) (by
      intro ψ hψ
      rw [← mulVec_mulVec]
      exact hS _ (kinetic_exchange _ _) _ (hc.preserves hS _ ψ hψ))
  rw [show ε+ε+ε=3*ε by ring,show G+(G+freeGates n m)+G=3*G+freeGates n m by ring,
    show d+(d+Free.axisCost m)+d=3*d+Free.axisCost m by omega] at hj
  exact hj.mono le_rfl le_rfl le_rfl le_rfl le_rfl (by unfold work; omega)

theorem assemble (r : ScalarSample p T b)
    (hl' : n ≤ l) (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 1 ≤ q) (hS : Sector S)
    (hp : Height (4*b+5) (-r.time.down*r.kappa))
    (he : 0 ≤ ε) (hg : 0 ≤ G)
    (h : ∀ h : 0 < r.beta, ∀ z : Stage, z.Used r h n m →
      Scheduled S (z.evolution r h n m g q) ε w G d l y) :
    Scheduled S (r.schedule q) (3*ε) w (3*G+freeGates n m) (3*d+Free.axisCost m) l (work y m b) := by
  unfold ScalarSample.schedule
  split
  next hβ =>
    split
    next hl =>
      exact (append_free hS (Stage.bare.flow r hβ g hn hm hq) hl' hm r.kappa r.time.down hp
        (h hβ .bare hl)).mono (by linarith) le_rfl (by linarith) (by omega) le_rfl
          (by unfold work; omega)
    next hh => exact high_assembly r hβ hl' hn hm hq hS hp (h hβ .rotation hh) (h hβ .central hh)
  next =>
    exact (Scheduled.identity S w l).mono (by positivity) le_rfl (by positivity) (Nat.zero_le _) le_rfl (by unfold work; omega)

theorem physical (r : ScalarSample p T b)
    (hl' : n ≤ l) (ha : p.Admissible n C) (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 0 ≤ T)
    (he : 0 < ε) (he' : ε < 1/2)
    (hb : roundingBits C (budgetLog n m T ε) ≤ b)
    (hq : frameOrder C (budgetLog n m T ε) ≤ q) (hS : Sector S)
    (hg : 0 ≤ G)
    (h : ∀ h : 0 < r.beta, ∀ z : Stage, z.Used r h n m →
      Scheduled S (z.evolution r h n m g q) (ε/16) w G d l y) :
    Scheduled S (lab p T) (3*ε/4) w (3*G+freeGates n m) (3*d+Free.axisCost m) l (work y m b) := by
  have hq' : 1 ≤ q := by unfold frameOrder at hq; omega
  have hL : budgetLog n m T ε ≤ b := by unfold roundingBits at hb; omega
  have ht' : T ≤ (2:ℝ)^b := by
    have h₁ := (scale_bounds hn hm ht he (by linarith : ε ≤ 1)).2.2.1
    exact (show T ≤ (2:ℝ)^budgetLog n m T ε by linarith).trans
      (pow_le_pow_right₀ (by norm_num) hL)
  have hp := ((height_time r ht ht').neg.mul (height_kappa r)).mono (by omega : b+b+(5+2*b) ≤ 4*b+5)
  have joint := assemble r hl' hn hm hq' hS hp (by positivity) hg h
  have hc : ‖(r.schedule q : Op n m g) - lab p T‖ ≤ ε/2 := by
    rw [norm_sub_rev,lab]
    exact r.schedule_error ha hn hm ht he (by linarith) hb hq
  exact (joint.change_target hc).mono (by linarith) le_rfl le_rfl le_rfl le_rfl le_rfl

end CoulombDynamics.FinalTime.Builder
