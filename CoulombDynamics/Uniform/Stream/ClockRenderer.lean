module

public import CoulombDynamics.Uniform.Stream.ClockReader
public import CoulombDynamics.Uniform.Stream.ClockCircuit
public import CoulombDynamics.Uniform.Stream.ClockProduct
public import CoulombDynamics.Execution.PrintableGates

/-!
# Expanding the two free rotations directly from the clock registers

The renderer receives a signed prefactor code and the three natural
registers returned by the clock. The real times appear only in its
correctness theorem.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Fermion Model Workspace
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)
open FinalTime.Builder
open Returns Returns.Streaming

variable {n m g w L a k C : ℕ} {P : Parameters} {t h T δ : ℝ} {r : Overhead}

def turnAngle (b : ℕ) (i f : ℤ) := gridValue (b+b) (-i * max 0 (f-1))

def rotation (n g w b : ℕ) (hm : 1 ≤ m) (j : ℤ) :
    Walk n (freeWork m) (freeWork m)
      (Code.compile (Free.circuit n g (Fin w) hm (gridValue (b+b) j))) := by
  let x := Walk.scan (r:=Free.axisCost m) (n*3)
    (fun i : Free.Axes n => Code.onWires (Free.wire m g (Fin w) i)
      (centeredSquare (Free.first hm) (gridValue (b+b) j) m))
    (fun _ => by simp [Free.axisCost]) (by simp [Free.Axes])
  exact (x.scale (show n*3 ≤ 3*n by omega)).compile.mono le_rfl le_rfl
    (by unfold freeWork; omega)

def turn (n g w b : ℕ) (hm : 1 ≤ m) (i f : ℤ) :=
  rotation n g w b hm (-i * max 0 (f-1))

def render (n g w b : ℕ) (hm : 1 ≤ m) (f : ℤ) (mode : Picture) :
    Renderer (Register n m g w) := fun v body =>
  match mode with
  | .laboratory => body
  | .interaction =>
    let u := magnitudes b v f
    ((rotation n g w b hm (-(u .gap:ℤ))).code.append body).append
      (rotation n g w b hm (u .half)).code

theorem render_eq (n g w : ℕ) (hm : 1 ≤ m) {v : Reg → ℕ} (hv : Outputs (L+7) a k t h v)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hu : t+h ≤ (2:ℝ)^L)
    (f : DyadicSample (L+7) (physicalPrefactor P)) (s : Stream (Gate (Register n m g w))) :
    render n g w (L+7) hm f.code .interaction v s =
      ((turn n g w (L+7) hm (v .gap) f.code).code.append s).append
        (turn n g w (L+7) hm (-(v .half:ℤ)) f.code).code := by
  obtain ⟨hx,hy⟩ := hv.products ht hh hu f
  simp only [render,turn]
  rw [hx,hy]

theorem render_printable (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (hh : 0 < h) (ht' : t+h ≤ T)
    (hd : 0 < δ) (hd' : δ < 1/2) (hL : budgetLog n m T (δ/3) ≤ L)
    {v : Reg → ℕ} (hv : Outputs (L+7) a k t h v)
    (f : DyadicSample (L+7) (physicalPrefactor P)) (mode : Picture)
    {s : Stream (Gate (Register n m g (r L)))} (hs : Program.Printable (r L) s.emit) :
    Program.Printable (charge r L) (render n g (r L) (L+7) hm f.code mode v s).emit := by
  have hc : r L ≤ charge r L := by rw [charge_eq,overhead_apply]; omega
  cases mode
  · exact hs.mono hc
  have h₀ : 0 < δ/3 := by linarith
  have h₁ : δ/3 ≤ 1 := by linarith
  have hT : 0 ≤ T := by linarith
  have hu : 1+T ≤ (2:ℝ)^L :=
    (scale_bounds hn hm hT h₀ h₁).2.2.1.trans (pow_le_pow_right₀ (by norm_num) hL)
  have ha := free_printable n g (r L) hm (t:=t) ⟨_,hv.left⟩ f
    (by rw [abs_of_nonneg ht]; linarith)
  have hb := free_printable n g (r L) hm (t:=-(t+h)) ⟨_,hv.right⟩ f
    (by rw [abs_neg,abs_of_nonneg (by linarith : 0 ≤ t+h)]; linarith)
  have hfree := Free.axisCost_le hn hm hT h₀ h₁ hL
  have hcost : 4*Free.axisCost m+(4*L+25) ≤ charge r L := by
    rw [charge_eq,overhead_apply]
    omega
  rw [render_eq _ _ _ _ hv ht hh.le (by linarith) f]
  simp only [Stream.emit_append,Walk.emit]
  exact ((ha.mono hcost).append (hs.mono hc)).append (hb.mono hcost)

def Suitable (P : Parameters) (h δ : ℝ) (r : Overhead) (L : ℕ)
    (s : Stream (Gate (Register n m g (r L)))) : Prop :=
  let G := gateBound (r L) n m P h
  Clean (legal n m g (Fin (r L))) Alternating s.emit (lab P h) (δ/3) ∧
    (s.emit.length:ℝ) ≤ G ∧ s.Bound (r L) (r L) ((volume n G+1)*r L)

theorem rendered (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (hh : 0 < h) (ht' : t+h ≤ T)
    (hd : 0 < δ) (hd' : δ < 1/2) (hL : budgetLog n m T (δ/3) ≤ L)
    {v : Reg → ℕ} (hv : Outputs (L+7) a k t h v)
    (f : DyadicSample (L+7) (physicalPrefactor P)) (mode : Picture)
    {s : Stream (Gate (Register n m g (r L)))} (hs : Suitable P h δ r L s) :
    let p := render n g (r L) (L+7) hm f.code mode v s
    let G := gateBound (overhead r L) n m P h
    Clean (legal n m g (Fin (r L))) Alternating p.emit (Model.step mode P t h) δ ∧
      (p.emit.length:ℝ) ≤ G ∧ p.Bound (charge r L) (charge r L)
        ((volume n G+1)*charge r L) := by
  obtain ⟨hp,hg,hs⟩ := hs
  let xp : Walk (volume n (gateBound (r L) n m P h)) (r L) (r L) s.emit := ⟨s,rfl,hs⟩
  have hG := gateBound_mono (n:=n) (m:=m) (P:=P) (overhead_dominates r L) hh.le
  let y := xp.mono (volume_mono n hG) le_rfl le_rfl
  cases mode with
  | laboratory =>
    have ha : r L ≤ charge r L := by rw [charge_eq,overhead_apply]; omega
    simp only [render,step_laboratory]
    exact ⟨hp.weaken (by linarith),hg.trans hG,(y.mono le_rfl ha ha).bound⟩
  | interaction =>
    obtain ⟨hc,hg',_⟩ := interval hn hm ht hh ht' hd hd' hL hv f hp hg xp
    have hh' := Free.axisCost_le hn hm (by linarith : 0 ≤ T)
      (by linarith : 0 < δ/3) (by linarith : δ/3 ≤ 1) hL
    have hv' : n ≤ volume n (gateBound (overhead r L) n m P h) := Nat.le_add_right _ _
    let x := (turn n g (r L) (L+7) hm (v .gap) f.code).mono hv' le_rfl le_rfl
    let z := (turn n g (r L) (L+7) hm (-(v .half:ℤ)) f.code).mono hv' le_rfl le_rfl
    have hu : t+h ≤ (2:ℝ)^L := ht'.trans <| le_trans (by linarith : T ≤ 1+T)
      (((scale_bounds hn hm (by linarith : 0 ≤ T) (by linarith : 0 < δ/3)
        (by linarith)).2.2.1).trans (pow_le_pow_right₀ (by norm_num) hL))
    simp only [render_eq _ _ _ _ hv ht hh.le hu f,Stream.emit_append,Walk.emit]
    refine ⟨hc,hg',(((x.append y).append z).mono le_rfl ?_ ?_).bound⟩ <;>
      change _ ≤ charge r L <;> rw [charge_eq,overhead_apply] <;> unfold freeWork <;> omega

end CoulombDynamics.Uniform.Clock
