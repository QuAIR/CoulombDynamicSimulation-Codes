module

public import CoulombDynamics.Endpoints.Maker.Loop
public import CoulombDynamics.Endpoints.Builder.Assembly
public import CoulombDynamics.Uniform.Stream.TaggedIndex
public import CoulombDynamics.Workspace.LabelPhase

/-!
# Reusing the rotation word on the inverse and forward paths
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform Matrix Workspace Builder

open scoped Matrix.Norms.L2Operator

variable {n m g b w q d C l y : ℕ} {S : (Config n m g → ℂ) → Prop} {G ε T : ℝ}
    {p : Parameters}

def free_implementation (w : ℕ) (S : (Config n m g → ℂ) → Prop)
    (hl : n ≤ l) (hm : 1 ≤ m) (κ t : ℝ)
    (v : Fraction) (hv : v.Fits (4*b+5)) (he : v.value = -t*κ) :
    Execution.MarkedBuilt S (evolve (Frame.kinetic (energy κ)) t) 0 w (freeGates n m) (Free.axisCost m) l (freeWork m+(4*b+5)) := by
  let f := fun a : Free.Axes n => Code.onWires (Free.wire m g (Fin w) a)
    (centeredSquare (Free.first hm) v.value m)
  have hf (a : Free.Axes n) : (f a).length ≤ Free.axisCost m := by simp [f,Free.axisCost]
  have ha : Fintype.card (Free.Axes n) ≤ n*3 := by simp [Free.Axes]
  have h : m ≤ 2^Nat.clog 2 (2*m+1) :=
    (show m ≤ 2*m+1 by omega).trans (Nat.le_pow_clog (by decide) _)
  let y := Uniform.Walk.scan (n*3) f hf ha
  let z := Annotated.scanAt (n*3) f hf ha (fun a =>
    (centeredSquare_labelled (Free.first hm) (b:=4*b+5) (t:=v.value) ⟨v,hv,rfl⟩
      (Leaf.RationalWord.nat _ h)).onWires (Free.wire m g (Fin w) a))
  have hl' : n*3 ≤ 3*l := by omega
  let x := (y.scale hl').compile.mono le_rfl (Nat.le_add_right _ (4*b+5))
    (by unfold freeWork; omega : 1 ≤ freeWork m+(4*b+5))
  refine ⟨⟨Code.compile (Free.circuit n g (Fin w) hm v.value),?_,?_,Free.circuit_depth _ _ _ _ _,
    (Free.circuit_printable n g (Fin w) hm hv.height).compile.mono
      (by unfold freeWork Free.axisCost; omega), x⟩,
    z.compile.mono (by unfold freeWork Free.axisCost; omega)⟩
  · rw [he]
    exact (Free.kinetic_clean n g hm κ t).restrict fun _ _ => trivial
  · simp [freeGates]

def append_free {F : ℝ → Op n m g} {t : ℝ} (hS : Sector S) (hF : Flow F)
    (hl : n ≤ l) (hm : 1 ≤ m) (κ s : ℝ)
    (v : Fraction) (hv : v.Fits (4*b+5)) (he : v.value = -s*κ)
    (h : Execution.MarkedBuilt S (ordered F t) ε w G d l y) :
    Execution.MarkedBuilt S (evolve (Frame.kinetic (energy κ)) s * ordered F t) ε w
      (G+freeGates n m) (d+Free.axisCost m) l (y+(freeWork m+(4*b+5))+1) := by
  exact (h.chain (free_implementation w S hl hm κ s v hv he)
    (hF.unitary t) (hF.preserves hS t)).mono (add_zero _).le le_rfl le_rfl le_rfl le_rfl le_rfl

def high_assembly (r : ScalarSample p T b) (h : 0 < r.beta)
    (hl' : n ≤ l) (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 1 ≤ q) (hS : Sector S)
    (hp : (phase r).Fits (4*b+5))
    (hR : Execution.MarkedBuilt S (Stage.rotation.evolution r h n m g q) ε w G d l y)
    (hC : Execution.MarkedBuilt S (Stage.central.evolution r h n m g q) ε w G d l y) :
    Execution.MarkedBuilt S (highSchedule (r.box h) r.table r.kappa (r.scale n m q) q r.time.down)
      (3*ε) w (3*G+freeGates n m) (3*d+Free.axisCost m) l (work y m b) := by
  have hr := Stage.rotation.flow r h g hn hm hq
  have hc := Stage.central.flow r h g hn hm hq
  let K : Op n m g := evolve (Frame.kinetic (energy r.kappa)) r.time.down
  have hk : K ∈ unitaryGroup _ ℂ := evolve_unitary (kinetic_hermitian _) _
  let hg := append_free hS hc hl' hm r.kappa r.time.down (phase r) hp (phase_value r) hC
  let hj := hR.shared_inverse hg (hr.unitary _) ((unitaryGroup _ ℂ).mul_mem hk (hc.unitary _))
    (hr.reverses hS _) (by
      intro ψ hψ
      rw [← mulVec_mulVec]
      exact hS _ (kinetic_exchange _ _) _ (hc.preserves hS _ ψ hψ)) (fun _ hψ => hψ)
  exact hj.mono (by linarith) le_rfl (by linarith) (by omega) le_rfl (by unfold work; omega)

end CoulombDynamics.FinalTime.Maker
