module

public import CoulombDynamics.Uniform.Stream.ClockOutput

/-!
# Reader formulas without a stored intermediate list

The first identity fuses both the delay query and the call to the
single-interval provider with the input fold. The second runs on
one request, computed once, with a bounded iteration counter.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model FinalTime.Builder Returns Returns.Streaming

variable {n m g L a K : ℕ} {P : Parameters} {T ε δ : ℝ} {r : Overhead}
    {W β : Type} {mode : Picture}

def ask (L a : ℕ) (F : Body W) (s : ∀ t : ℝ, Supply P t) (h : ℝ) : Request W :=
  ((s h).time (L+7+a+1) |>.code.toNat,F h 0)

theorem requests_schedule (L a : ℕ) (F : Body W) (s : ∀ t : ℝ, Supply P t)
    (gaps : List ℝ) (pos : ∀ h ∈ gaps, 0 < h) :
    requests F (schedule L a gaps pos s) = gaps.map (ask L a F s) := by
  rw [requests,schedule,List.map_map]
  change gaps.attach.map (ask L a F s ∘ Subtype.val) = _
  exact List.attach_map_val

def incoming (D : Reader W) (L a : ℕ) (F : Body W) (s : ∀ t : ℝ, Supply P t)
    (receive : β → Event W → β) (u : β) (gaps : List ℝ) :=
  (gaps.foldl (fun x h => D.consume receive x (ask L a F s h)) (0,u)).2

theorem incoming_eq (D : Reader W) (L a : ℕ) (F : Body W) (s : ∀ t : ℝ, Supply P t)
    (receive : β → Event W → β) (u : β) (gaps : List ℝ) (pos : ∀ h ∈ gaps, 0 < h) :
    incoming D L a F s receive u gaps = D.scan F receive u (schedule L a gaps pos s) := by
  rw [D.scan_eq,← D.send_eq,requests_schedule,Reader.send,List.foldl_map]
  rfl

variable {F : Body (Register n m g (r L))} {l : Run n m g (r L)}
    {D : Reader (Register n m g (r L))}

theorem Ledger.supplied (s : ∀ t : ℝ, Supply P t) (gaps : List ℝ)
    (pos : ∀ h ∈ gaps, 0 < h)
    (h : Ledger D F P mode δ 0 0 (schedule L a gaps pos s) l)
    (consume : β → Option (Gate (Register n m g (r L))) → β) (u : β) :
    incoming D L a F s (updateEvent consume) u gaps = (marked l).foldl consume u := by
  rw [incoming_eq _ _ _ _ _ _ _ _ pos,h.deliver]

theorem Ledger.equal_gaps (hm : 1 ≤ m) (f : ℤ) (v : Item (L+7) a)
    (h : Ledger (driver n g hm L a r f mode) F P mode δ 0 0 (List.replicate K v) l)
    (hk : K ≤ 2^a) (ht : K*v.delay ≤ 2^L)
    (consume : β → Option (Gate (Register n m g (r L))) → β) (u : β) :
    let D := driver n g hm L a r f mode
    (D.indexed (request F v) (updateEvent consume))^[K] (0,u) =
      (K,(marked l).foldl consume u) := by
  let D := driver n g hm L a r f mode
  have hx := (D.indexed_eq (request F v) (updateEvent consume) u v rfl hk ht).1
  refine hx.trans ?_
  have hh := h.deliver consume u
  rw [Reader.scan_eq,← Reader.send_eq,requests,List.map_replicate] at hh
  exact congrArg (Prod.mk K) hh

end CoulombDynamics.Uniform.Clock
