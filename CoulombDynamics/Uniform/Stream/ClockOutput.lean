module

public import CoulombDynamics.Uniform.Stream.ClockSchedule

/-!
# A common reader for the prescribed output times

The laboratory calls are chosen for the entire horizon, independently
of the delay list. The reader accepts each call on demand. Its time
kernel and its dispatch loop require no random access to past calls.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model FinalTime.Builder Returns Returns.Streaming
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)

variable {n m g C L a K : ℕ} {P : Parameters} {T ε : ℝ} {r : Overhead}

theorem laboratory_calls (hs : FermionFamily g C r) (hi : FinalTime.Instance P n m C T ε)
    (hk : 1 ≤ K) (hL : L = outputLog n m T (ε/2) K) :
    ∃ F : Body (Register n m g (r L)), Handles P T ε K r L F ∧
      ∀ h, 0 < h → h ≤ T → ∀ i, Program.Printable (r L) (F h i).emit := by
  have he := hi.accuracy
  have he' := hi.tol
  have hlog := (outputLog_sufficient n m hi.time (by linarith : 0 < ε/2) hk).trans hL.ge
  obtain ⟨hd,hd'⟩ := per_cut hk (by linarith : 0 < ε/2) (by linarith)
  have aux : ∀ h, ∃ s : Stream (Gate (Register n m g (r L))),
      0 < h → h ≤ T → Suitable P h (ε/2/K) r L s ∧ Program.Printable (r L) s.emit := by
    intro h
    by_cases ok : 0 < h ∧ h ≤ T
    · obtain ⟨p,hp,hg,hsrc,⟨x⟩⟩ := laboratory hs hi.electrons hi.cutoff hi.admissible
        ok.1.le ok.2 (by linarith) (by linarith) hlog
      refine ⟨x.code,fun _ _ => ?_⟩
      rw [Suitable,x.emit]
      exact ⟨⟨hp,hg,x.bound⟩,hsrc⟩
    exact ⟨.leaf [],fun h₁ h₂ => (ok ⟨h₁,h₂⟩).elim⟩
  choose F hF using aux
  exact ⟨fun h _ => F h,fun h h₁ h₂ _ => (hF h h₁ h₂).1,fun h h₁ h₂ _ => (hF h h₁ h₂).2⟩

theorem execute (hs : FermionFamily g C r) (hi : FinalTime.Instance P n m C T ε) (hk : 1 ≤ K) :
    let L := outputLog n m T (ε/2) K
    let a := Nat.clog 2 K
    ∃ F : Body (Register n m g (r L)),
      ∀ (f : DyadicSample (L+7) (physicalPrefactor P)) (mode : Picture)
        (items : List (Item (L+7) a)), elapsed items = T → items.length = K →
        ∃ l : Run n m g (r L),
          Executed (driver n g hi.cutoff L a r f.code mode) F P mode ε items l ∧
          Reserved P mode ε (FinalTime.operationError (overhead r) L) (charge r L) l := by
  let L := outputLog n m T (ε/2) K
  let a := Nat.clog 2 K
  obtain ⟨F,hF,hsrc⟩ := laboratory_calls hs hi hk (L:=L) rfl
  refine ⟨F,?_⟩
  intro f mode items ht hK
  obtain ⟨l,h⟩ := pass hi hk (Nat.le_pow_clog (b:=2) (by decide) K)
    (L:=L) rfl F hF f mode items ht hK
  exact ⟨l,h,h.pass.sources (source F items ht hsrc),
    by unfold FinalTime.operationError; positivity,ε/2,h.reserve⟩

def schedule (L a : ℕ) (gaps : List ℝ) (pos : ∀ h ∈ gaps, 0 < h)
    (s : ∀ t : ℝ, Supply P t) : List (Item (L+7) a) :=
  gaps.attach.map fun x => ⟨x.val,pos x.val x.property,(s x.val).time (L+7+a+1),0⟩

theorem schedule_delays (L a : ℕ) (gaps : List ℝ) (pos : ∀ h ∈ gaps, 0 < h)
    (s : ∀ t : ℝ, Supply P t) : (schedule L a gaps pos s).map Item.delay = gaps := by
  simp [schedule,Function.comp_def]

theorem schedules (hs : FermionFamily g C r) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ha : P.Admissible n C) (he : 0 < ε) (he' : ε < 1/2)
    (gaps : List ℝ) (pos : ∀ h ∈ gaps, 0 < h) (hk : 1 ≤ gaps.length) :
    let L := outputLog n m gaps.sum (ε/2) gaps.length
    let a := Nat.clog 2 gaps.length
    ∃ F : Body (Register n m g (r L)), ∀ s : ∀ t : ℝ, Supply P t, ∀ mode : Picture,
      let f := ((s gaps.sum).sample (L+7)).prefactor
      let D := driver n g hm L a r f.code mode
      let items := schedule L a gaps pos s
      ∃ l : Run n m g (r L), RunSpec P mode ε gaps
        (returnBound (overhead r L) n m gaps.length P gaps.sum) l ∧
        Executed D F P mode ε items l ∧
        Reserved P mode ε (FinalTime.operationError (overhead r) L) (charge r L) l := by
  let L := outputLog n m gaps.sum (ε/2) gaps.length
  let a := Nat.clog 2 gaps.length
  have hi : FinalTime.Instance P n m C gaps.sum ε :=
    ⟨ha,hn,hm,List.sum_nonneg (fun h hh => (pos h hh).le),he,he'⟩
  obtain ⟨F,hF⟩ := execute hs hi hk
  refine ⟨F,?_⟩
  intro s mode
  have ht : elapsed (schedule L a gaps pos s) = gaps.sum := by rw [elapsed,schedule_delays]
  have hl : (schedule L a gaps pos s).length = gaps.length := by simp [schedule]
  obtain ⟨l,h,v⟩ := hF ((s gaps.sum).sample (L+7)).prefactor mode _ ht hl
  refine ⟨l,?_,h,v⟩
  have hr := h.exact
  rw [schedule_delays,hl,ht] at hr
  exact hr

end CoulombDynamics.Uniform.Clock
