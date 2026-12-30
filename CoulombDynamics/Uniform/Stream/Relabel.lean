module

public import CoulombDynamics.Uniform.Stream.Decorate
public import CoulombDynamics.Uniform.Stream.Accounting

/-!
# Exact transfer of access and space costs across local rendering
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Walk

open Execution Stream.Cursor

variable {α β γ : Type} {n r bits : ℕ} {work : ℝ} {p : List α} {q : List β}
    {x : Walk n r r p} {y : Walk n r r q} {g : α → β}

theorem event_log (e : x.code.map g = y.code) :
    y.events = x.events.map (Dispatch.map g) := by
  rw [events,events,← e,reports_map]

theorem load_equal (e : x.code.map g = y.code) : y.load = x.load := by
  rw [load,load,event_log e,← e,Stream.visits_map,List.length_map,List.map_map]
  rfl

theorem bank_equal (e : x.code.map g = y.code) (k : ℕ)
    (a : γ → Dispatch α → γ) (u : γ) {δ : Type} (b : δ → Dispatch β → δ) (v : δ) :
    (x.send a u k).2 = (y.send b v k).2 := by
  simp only [send,serve_eq,← e]
  generalize (1:ℕ) = z
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [drive,dispatch_map,Dispatch.bank_map]
    split
    · rfl
    exact ih _

theorem account_of (x : Walk n r r p) (hl : (x.load:ℝ) ≤ work)
    (hb : ∀ j, (x.send (fun _ _ => ()) () j).2 < 2^bits) :
    Account x bits work := by
  refine ⟨x.events_spec.1,x.events_spec.2,fun a ha => (x.one_event a ha).access.trans
    (by omega),hl,x.send_eq,?_,x.feed_eq⟩
  intro γ receive u j
  rw [send,serve_eq]
  simpa only [send,serve_eq] using hb j

theorem account_iff (e : x.code.map g = y.code) :
    Account x bits work ↔ Account y bits work := by
  have hb (j : ℕ) := bank_equal e j (fun _ _ => ()) () (fun _ _ => ()) ()
  constructor
  · intro h
    apply account_of
    · rw [load_equal e]
      exact h.combined
    exact fun j => (hb j).symm.trans_lt (h.cursor _ _ _)
  intro h
  apply account_of
  · rw [← load_equal e]
    exact h.combined
  exact fun j => (hb j).trans_lt (h.cursor _ _ _)

theorem Streamed.map (h : Streamed p n r bits work) (f : α → β) :
    Streamed (p.map f) n r bits work := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z.map f,(account_iff (x:=z) (y:=z.map f) (g:=f) rfl).mp hz⟩

end CoulombDynamics.Uniform.Walk
