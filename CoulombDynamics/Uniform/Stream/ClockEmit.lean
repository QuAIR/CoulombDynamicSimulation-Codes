module

public import CoulombDynamics.Uniform.Stream.ClockCalls

/-!
# Exact prefix emission with finite descriptions at every dispatch

An event can be idle, a delimiter, or a physical gate. Only the last
case needs a pulse description. All statements use the reader on the
incoming prefix, so no later gap is needed to emit an earlier cut.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model FinalTime.Builder Returns Returns.Streaming Stream.Cursor

variable {n m g L a c : ℕ} {P : Parameters} {δ : ℝ} {r : Overhead}
    {β : Type} {mode : Picture} {F : Body (Register n m g (r L))}
    {l : Run n m g (r L)} {D : Reader (Register n m g (r L))}
    {items : List (Item (L+7) a)}

theorem Ledger.deliver_prefix (h : Ledger D F P mode δ 0 0 items l) (i : ℕ)
    (consume : β → Option (Gate (Register n m g (r L))) → β) (u : β) :
    D.scan F (updateEvent consume) u (items.take i) = (marked (l.take i)).foldl consume u := by
  rw [Reader.scan_eq,update_eq,h.prefixes]

theorem Ledger.supplied_prefix (s : ∀ t : ℝ, Supply P t) (gaps : List ℝ)
    (pos : ∀ h ∈ gaps, 0 < h)
    (h : Ledger D F P mode δ 0 0 (schedule L a gaps pos s) l) (i : ℕ)
    (consume : β → Option (Gate (Register n m g (r L))) → β) (u : β) :
    incoming D L a F s (updateEvent consume) u (gaps.take i) =
      (marked (l.take i)).foldl consume u := by
  rw [← h.deliver_prefix,Reader.scan_eq,← Reader.send_eq]
  have he : requests F ((schedule L a gaps pos s).take i) =
      (gaps.take i).map (ask L a F s) := by
    simp only [requests,List.map_take]
    exact congrArg (List.take i) (requests_schedule L a F s gaps pos)
  rw [he,Reader.send,List.foldl_map]
  rfl

theorem Ledger.prefix_gates (h : Ledger D F P mode δ 0 0 items l) (i : ℕ) :
    ((D.journal 0 (requests F (items.take i))).filterMap Dispatch.out).filterMap id =
      Timeline.word (l.take i) := by
  rw [h.prefixes,erase_marks]

theorem Ledger.printed (h : Ledger D F P mode δ 0 0 items l) (i : ℕ)
    (hp : ∀ z ∈ l, Program.Printable c z.gates)
    (e : Event (Register n m g (r L))) (he : e ∈ D.journal 0 (requests F (items.take i)))
    (g₀ : Gate (Register n m g (r L))) (hg : e.out = some (some g₀)) :
    ∃ u : Instruction (Register n m g (r L)), u.gate = g₀ ∧ Pulse.Printable c u.pulse := by
  have hx : g₀ ∈ Timeline.word (l.take i) := by
    rw [← h.prefix_gates]
    exact List.mem_filterMap.mpr ⟨some g₀,List.mem_filterMap.mpr ⟨e,he,hg⟩,rfl⟩
  obtain ⟨z,hz,hg'⟩ := List.mem_flatMap.mp hx
  exact hp z (List.mem_of_mem_take hz) g₀ hg'

end CoulombDynamics.Uniform.Clock
