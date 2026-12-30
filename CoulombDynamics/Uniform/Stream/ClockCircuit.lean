module

public import CoulombDynamics.Uniform.Stream.ClockPrefix
public import CoulombDynamics.Returns.Streaming.Output

/-!
# Executing a return interval with the computed clock words

Either clock supplies the exact signed instructions for the two free
rotations. The middle program is the same laboratory program and needs
only the current delay. All three programs share their workspace.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Fermion Model Workspace Matrix
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)
open FinalTime.Builder
open Returns Returns.Streaming

variable {n m g w c L a k C : ℕ} {P : Parameters} {t h T δ : ℝ} {r : Overhead}

def spin (n g w : ℕ) (hm : 1 ≤ m) (v : DyadicSample (L+7) t)
    (f : DyadicSample (L+7) (physicalPrefactor P)) : DataProgram n m g w :=
  Code.compile (Free.circuit n g (Fin w) hm
    (gridValue ((L+7)+(L+7)) (Free.code v f)))

theorem spin_info (g w : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : |t| ≤ T)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hL : budgetLog n m T δ ≤ L)
    (v : DyadicSample (L+7) t) (f : DyadicSample (L+7) (physicalPrefactor P)) :
    let p := spin n g w hm v f
    Clean (legal n m g (Fin w)) (fun _ => True) p (free P t) δ ∧
      p.length = n*3*Free.axisCost m ∧ Nonempty (Walk n (freeWork m) (freeWork m) p) := by
  refine ⟨Free.rounded_clean g v f hn hm ht hd hd' (by omega),?_,⟨?_⟩⟩
  · rw [spin,Code.length_compile,Free.circuit_length]
  let θ := gridValue ((L+7)+(L+7)) (Free.code v f)
  let x := Walk.scan (r:=Free.axisCost m) (n*3)
    (fun i : Free.Axes n => Code.onWires (Free.wire m g (Fin w) i)
      (centeredSquare (Free.first hm) θ m))
    (fun _ => by simp [Free.axisCost]) (by simp [Free.Axes])
  exact (x.scale (show n*3 ≤ 3*n by omega)).compile.mono le_rfl le_rfl
    (by unfold freeWork; omega)

variable {v : Reg → ℕ}

def surround (hm : 1 ≤ m) (hv : Outputs (L+7) a k t h v)
    (f : DyadicSample (L+7) (physicalPrefactor P)) (p : DataProgram n m g w) :=
  spin n g w hm (t:=t) ⟨_,hv.left⟩ f ++ p ++
  spin n g w hm (t:=-(t+h)) ⟨_,hv.right⟩ f

theorem interval (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (hh : 0 < h) (ht' : t+h ≤ T)
    (hd : 0 < δ) (hd' : δ < 1/2) (hL : budgetLog n m T (δ/3) ≤ L)
    (hv : Outputs (L+7) a k t h v)
    (f : DyadicSample (L+7) (physicalPrefactor P))
    {p : DataProgram n m g (r L)}
    (hp : Clean (legal n m g (Fin (r L))) Alternating p (lab P h) (δ/3))
    (hg : (p.length:ℝ) ≤ gateBound (r L) n m P h)
    (xp : Walk (volume n (gateBound (r L) n m P h)) (r L) (r L) p) :
    let q := surround hm hv f p
    let G := gateBound (overhead r L) n m P h
    Clean (legal n m g (Fin (r L))) Alternating q (Model.step .interaction P t h) δ ∧
    (q.length:ℝ) ≤ G ∧ Nonempty (Walk (volume n G) (charge r L) (charge r L) q) := by
  have hd₀ : 0 < δ/3 := by linarith
  have hd₁ : δ/3 ≤ 1 := by linarith
  obtain ⟨ha,ca,⟨xa⟩⟩ := spin_info g (r L) hn hm
    (show |t| ≤ T by rw [abs_of_nonneg ht]; linarith) hd₀ hd₁ hL ⟨_,hv.left⟩ f
  obtain ⟨hc,cc,⟨xc⟩⟩ := spin_info g (r L) hn hm
    (show |-(t+h)| ≤ T by rw [abs_neg,abs_of_nonneg (by linarith : 0 ≤ t+h)]; exact ht')
    hd₀ hd₁ hL ⟨_,hv.right⟩ f
  refine ⟨?_,?_,⟨?_⟩⟩
  · rw [step_interaction,mul_assoc,← show δ/3+δ/3+δ/3 = δ by ring]
    have hab := (ha.restrict (S':=Alternating) (fun _ _ => trivial)).append hp
      (free_unitary P t) (fun _ hx => preserves_fermions (fun π => permOp_free P π t) hx)
    exact hab.append hc (mul_mem (lab_unitary P h) (free_unitary P t)) (fun _ _ => trivial)
  · rw [surround,List.length_append,List.length_append,ca,cc]
    apply le_trans _ (gate_free_allowance r P hn hm (by linarith : 0 ≤ T) hd₀ hd₁ hL hh.le)
    push_cast
    linarith
  have hV := volume_mono n
    (gateBound_mono (n:=n) (m:=m) (P:=P) (overhead_dominates r L) hh.le)
  have hV' : n ≤ volume n (gateBound (overhead r L) n m P h) := Nat.le_add_right _ _
  let x := xa.mono hV' le_rfl le_rfl
  let y := xp.mono hV le_rfl le_rfl
  let z := xc.mono hV' le_rfl le_rfl
  have hh' := Free.axisCost_le hn hm (by linarith : 0 ≤ T) hd₀ hd₁ hL
  refine ((x.append y).append z).mono le_rfl ?_ ?_ <;>
    rw [charge_eq,overhead_apply] <;> unfold freeWork <;> omega

end CoulombDynamics.Uniform.Clock
