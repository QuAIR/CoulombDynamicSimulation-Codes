module

public import CoulombDynamics.Uniform.Stream.ClockRegular

/-!
# Output specifications for a single forward pass

Both the ideal gate list and any allowed gate-by-gate replacement
can be delivered by the same reader. Replacement acts only on actual
gates. The reader's idle events and cut markers are preserved.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model FinalTime.Builder Returns Returns.Streaming
open Stream.Cursor
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)

variable {n m g C L a K : ℕ} {P : Parameters} {T ε δ : ℝ} {r : Overhead}
    {W : Type} {mode : Picture} {β : Type}

def updateEvent (consume : β → Option (Gate W) → β) (u : β) (v : Event W) :=
  push consume u v.out

theorem update_eq (consume : β → Option (Gate W) → β) (u : β) (l : List (Event W)) :
    l.foldl (updateEvent consume) u = (l.filterMap Dispatch.out).foldl consume u := by
  induction l generalizing u with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons,ih,List.filterMap_cons,updateEvent]
    cases e.out <;> rfl

variable {D : Reader (Register n m g (r L))} {F : Body (Register n m g (r L))}
    {items : List (Item (L+7) a)} {l : Run n m g (r L)}

theorem Ledger.deliver (h : Ledger D F P mode δ 0 0 items l)
    (consume : β → Option (Gate (Register n m g (r L))) → β) (u : β) :
    D.scan F (updateEvent consume) u items = (marked l).foldl consume u := by
  rw [Reader.scan_eq,update_eq,h.markers]

theorem Ledger.deliver_replaced (h : Ledger D F P mode δ 0 0 items l) {η : ℝ}
    (q : Approximation η) (consume : β → Option (Gate (Register n m g (r L))) → β)
    (u : β) :
    D.scan F (updateEvent (fun x v => consume x (v.map q.gate))) u items =
      (marked (l.replace q)).foldl consume u := by
  rw [h.deliver,marked_replace,List.foldl_map]

theorem Ledger.spec (h : Ledger D F P mode δ 0 0 items l)
    (hd : 0 ≤ δ) (he : items.length * δ ≤ ε) :
    RunSpec P mode ε (items.map Item.delay)
      (returnBound (overhead r L) n m items.length P (elapsed items)) l := by
  have hl : l.length = items.length := by rw [← Timeline.length_gaps,h.gaps,List.length_map]
  have ht : l.elapsed = elapsed items := by rw [Timeline.elapsed,h.gaps]; rfl
  have hc := h.steps.budget.clean (ε:=ε) hd (by rwa [hl])
  refine ⟨h.gaps,?_,hc,hc.reduced,hc.certified⟩
  simpa only [hl,ht] using Returns.Steps.cost h.gates

structure Executed (D : Reader (Register n m g (r L))) (F : Body (Register n m g (r L)))
    (P : Parameters) (mode : Picture) (ε : ℝ) (items : List (Item (L+7) a))
    (l : Run n m g (r L)) : Prop where
  pass : Ledger D F P mode (ε/2/items.length) 0 0 items l
  exact : RunSpec P mode ε (items.map Item.delay)
    (returnBound (overhead r L) n m items.length P (elapsed items)) l
  stable : ∀ q : Approximation (FinalTime.operationError (overhead r) L),
    RunSpec P mode ε (items.map Item.delay)
      (returnBound (overhead r L) n m items.length P (elapsed items)) (l.replace q)
  reserve : CleanReturns (recordCode m g) mode P (ε/2) l ∧
    ε/2+l.word.length * FinalTime.operationError (overhead r) L ≤ ε

theorem Ledger.executed_le (h : Ledger D F P mode (ε/2/items.length) 0 0 items l)
    (hi : FinalTime.Instance P n m C (elapsed items) ε)
    (hk : 1 ≤ items.length)
    (hL : outputLog n m (elapsed items) (ε/2) items.length ≤ L) :
    Executed D F P mode ε items l := by
  have he := hi.accuracy
  have hk' : (items.length:ℝ) ≠ 0 := by positivity
  have hd : 0 ≤ ε/2/items.length := by positivity
  have hs : items.length*(ε/2/items.length) ≤ ε/2 := (mul_div_cancel₀ _ hk').le
  obtain ⟨_,hg,hc,_⟩ := h.spec hd hs
  have hL' : budgetLog n m (elapsed items) ε ≤ L := by
    refine le_trans ?_ hL
    exact (log_mono _ _ hi.time le_rfl (by positivity) (by linarith : ε/2 ≤ ε)).trans
      (by unfold outputLog; omega)
  have he' : (l.word.length:ℝ) ≤ 2^FinalTime.gateExponent (overhead r) L := by
    refine hg.trans ?_
    have hK : items.length ≤ 2^L := (Nat.le_pow_clog (b:=2) (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (by unfold outputLog at hL; omega))
    exact (size_bounds hi hL' hK (overhead r)).2
  have ha := FinalTime.cumulative_error hi hL' (r:=overhead r) he'
  have ht : ε/2+l.word.length*FinalTime.operationError (overhead r) L ≤ ε := by linarith
  refine ⟨h,h.spec hd (hs.trans (by linarith)),?_,hc,ht⟩
  intro q
  have hc' := hc.replace q (by unfold FinalTime.operationError; positivity) ht
  exact ⟨by simpa using h.gaps,by simpa using hg,hc',hc'.reduced,hc'.certified⟩

theorem Ledger.executed (h : Ledger D F P mode (ε/2/items.length) 0 0 items l)
    (hi : FinalTime.Instance P n m C (elapsed items) ε)
    (hk : 1 ≤ items.length)
    (hL : L = outputLog n m (elapsed items) (ε/2) items.length) :
    Executed D F P mode ε items l :=
  h.executed_le hi hk hL.ge

end CoulombDynamics.Uniform.Clock
