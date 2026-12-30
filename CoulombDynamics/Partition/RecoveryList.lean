module

public import CoulombDynamics.Partition.Close
public import CoulombDynamics.Partition.Extended
import Mathlib.Tactic.Linarith

/-!
# The actual gate list of the simultaneous three-call recovery

The two child widths may differ. Each inserted program only promises a
clean estimate on the encoded joint register. The intermediate reflections
are the products of local reflections from the batch.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Procedure

open Execution Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {D α β : Type} (a b c d : Program D) (p q : Procedure D)

def recovery : Procedure D :=
  ((((((quick a).serial p).serial (quick b)).serial q.reverse).serial (quick c)).serial p).finish d

variable [DecidableEq D] {a b c d p q} {v w t u i j : ℕ}

theorem recovery_fits (ha : RunsIn a i) (hb : RunsIn b i) (hc : RunsIn c i) (hd : RunsIn d i)
    (la : a.length ≤ j) (lb : b.length ≤ j) (lc : c.length ≤ j) (ld : d.length ≤ j)
    (hp : p.Fits v t) (hq : q.Fits w u) :
    (recovery a b c d p q).Fits (4*j+2*v+w) (4*i+2*t+u) := by
  have h := ((((((quick_fits ha la).serial hp).serial (quick_fits hb lb)).serial
    hq.reverse).serial (quick_fits hc lc)).serial hp).finish hd
  exact h.weaken (by omega) (by omega)

variable [Fintype D]

theorem recovery_idle (ha : Sends a 0 0) (hb : Sends b 0 0) (hc : Sends c 0 0)
    (hd : Sends d 0 0) (hp : p.Idle) (hq : q.Idle) : (recovery a b c d p q).Idle :=
  ((((((quick_idle ha).serial hp).serial (quick_idle hb)).serial
    hq.reverse).serial (quick_idle hc)).serial hp).finish hd

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {e : α ↪ Bits D} {f : β ↪ Bits D}
  {B : Batch α β} {U : Matrix α α ℂ} {r s h : ℝ} {F I : ℕ}

theorem recovery_acts (hB : B.Coherent)
    (ha : Program.eval a * encode e = encode f * B.input)
    (hb : Program.eval b * encode f = encode f * B.afterFirst)
    (hc : Program.eval c * encode f = encode f * B.beforeThird)
    (hd : Program.eval d * encode e * U = encode f * B.target)
    (hp : p.Acts f (B.invoke F) r) (hq : q.Acts f (B.invoke I) s)
    (he : ‖B.execute F I - B.target‖ ≤ h) :
    (recovery a b c d p q).Acts e U (2*r+s+h) := by
  have g₁ := gram_comp _ _ (hB.call F) hB.input
  have g₂ := gram_comp _ _ hB.afterFirst g₁
  have hi : ((B.invoke I)ᴴ)ᴴ * (B.invoke I)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (hB.call I)
  have g₃ := gram_comp _ _ hi g₂
  have g₄ := gram_comp _ _ hB.beforeThird g₃
  have t₁ := (quick_maps ha).serial hp hB.input
  have t₂ := t₁.serial (quick_acts hb) g₁
  have t₃ := t₂.serial (hq.reverse (hB.call I)) g₂
  have t₄ := t₃.serial (quick_acts hc) g₃
  have t₅ := t₄.serial hp g₄
  exact (t₅.finish hd he).weaken (by linarith)

end CoulombDynamics.Partition.Procedure
