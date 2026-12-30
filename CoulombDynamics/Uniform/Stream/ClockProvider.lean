module

public import CoulombDynamics.Uniform.Stream.ClockFine
public import CoulombDynamics.Uniform.Stream.ClockSchedule

/-!
# A laboratory subroutine called only on finite dyadic keys

Valid relates a program to the dyadic time decoded from the key.
The translation from a true gap to a key uses one signed answer,
clamps at zero and decrements with saturation. The accuracy, gate
and traversal budgets hold for every permitted answer to this query.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Fermion Returns Returns.Streaming FinalTime.Builder
open CoulombDynamics.Frame (DyadicSample)

abbrev Provider (n m g C L : ℕ) (r : Overhead) :=
  Key C L → Stream (Gate (Register n m g (r L)))

variable {n m g C L K : ℕ} {P : Parameters} {T h δ ε : ℝ} {r : Overhead}

def Valid (P : Parameters) (T δ : ℝ) (F : Provider n m g C L r) : Prop :=
  ∀ i, instant i ≤ T →
    let G := gateBound (r L) n m P (instant i)
    Clean (legal n m g (Fin (r L))) Alternating (F i).emit (lab P (instant i)) (3*δ/4) ∧
      ((F i).emit.length:ℝ) ≤ G ∧ Program.Printable (r L) (F i).emit ∧
      (F i).Bound (r L) (r L) ((volume n G+1)*r L)

theorem exists_provider (hs : FermionFamily g C r) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ha : P.Admissible n C) (hd : 0 < δ) (hd' : δ < 1/2) (hL : budgetLog n m T δ ≤ L) :
    ∃ F : Provider n m g C L r, Valid P T δ F := by
  have aux : ∀ i : Key C L, ∃ s : Stream (Gate (Register n m g (r L))),
      instant i ≤ T →
      let G := gateBound (r L) n m P (instant i)
      Clean (legal n m g (Fin (r L))) Alternating s.emit (lab P (instant i)) (3*δ/4) ∧
        (s.emit.length:ℝ) ≤ G ∧ Program.Printable (r L) s.emit ∧
        s.Bound (r L) (r L) ((volume n G+1)*r L) := by
    intro i
    by_cases h : instant i ≤ T
    · have ht := instant_nonnegative i
      have he := r.monotone ((log_mono n m ht h hd le_rfl).trans hL)
      obtain ⟨p,hp,hg,_,hsrc,⟨x⟩⟩ := (hs n m P (instant i) δ
        ⟨ha,hn,hm,ht,hd,hd'⟩).mono ht he
      refine ⟨x.code,fun _ => ?_⟩
      rw [x.emit]
      exact ⟨hp,hg,hsrc,x.bound⟩
    exact ⟨.leaf [],fun h' => (h h').elim⟩
  choose F hF using aux
  exact ⟨F,hF⟩

variable {F : Provider n m g C L r}

theorem Valid.call (hF : Valid P T (δ/3) F)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (hd : 0 < δ) (hd' : δ < 1/2) (hL : budgetLog n m T (δ/3) ≤ L)
    (hh : 0 ≤ h) (hu : h ≤ T) (v : DyadicSample (fine C L) h) :
    let s := F (toKey C L v.code)
    Suitable P h δ r L s ∧ Program.Printable (r L) s.emit := by
  obtain ⟨ht,he⟩ := rephase g ha hn hm (hh.trans hu) hh hu
    (by linarith : 0 < δ/3) (by linarith) hL v
  obtain ⟨hp,hg,hsrc,hb⟩ := hF _ (ht.trans hu)
  have hc : gateBound (r L) n m P (instant (toKey C L v.code)) ≤ gateBound (r L) n m P h := by
    unfold gateBound
    have := rate_nonneg n m P
    gcongr
  exact ⟨⟨(hp.replace he).weaken (by linarith),hg.trans hc,
    hb.mono le_rfl le_rfl (Nat.mul_le_mul_right _ (Nat.succ_le_succ (volume_mono _ hc)))⟩,hsrc⟩

def consult (F : Provider n m g C L r) (s : ∀ h : ℝ, Supply P h) :
    Body (Register n m g (r L)) := fun h _ => F (toKey C L ((s h).time (fine C L)).code)

theorem Valid.consult_le {F : Provider n m g C L r} (hF : Valid P T (ε/2/K/3) F)
    (hi : FinalTime.Instance P n m C T ε) (hk : 1 ≤ K)
    (hL : outputLog n m T (ε/2) K ≤ L) (s : ∀ h : ℝ, Supply P h) :
    Handles P T ε K r L (Clock.consult F s) ∧
      ∀ h, 0 < h → h ≤ T → ∀ i, Program.Printable (r L) (Clock.consult F s h i).emit := by
  have he := hi.accuracy
  have he' := hi.tol
  have hlog := (outputLog_sufficient n m hi.time (by linarith : 0 < ε/2) hk).trans hL
  obtain ⟨hd,hd'⟩ := per_cut hk (by linarith : 0 < ε/2) (by linarith)
  have hcall (h : ℝ) (hh : 0 < h) (hu : h ≤ T) :=
    hF.call hi.electrons hi.cutoff hi.admissible hd hd' hlog hh.le hu ((s h).time _)
  exact ⟨fun h hh hu _ => (hcall h hh hu).1,fun h hh hu _ => (hcall h hh hu).2⟩

theorem Valid.consult (hF : Valid P T (ε/2/K/3) F)
    (hi : FinalTime.Instance P n m C T ε) (hk : 1 ≤ K)
    (hL : L = outputLog n m T (ε/2) K) (s : ∀ h : ℝ, Supply P h) :
    Handles P T ε K r L (Clock.consult F s) ∧
      ∀ h, 0 < h → h ≤ T → ∀ i, Program.Printable (r L) (Clock.consult F s h i).emit :=
  hF.consult_le hi hk hL.ge s

end CoulombDynamics.Uniform.Clock
