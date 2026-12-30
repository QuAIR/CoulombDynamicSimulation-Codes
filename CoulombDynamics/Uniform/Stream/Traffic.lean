module

public import CoulombDynamics.Uniform.Stream.DFS

/-!
# Observable dispatches and total access counts

A consumer can receive one event on every dispatch. An idle event
does not emit a gate. If the gate type is itself optional, a cut marker
is still distinct from an idle event. The trace below is used to state
the accounting theorem. The consumer loop never stores it.
-/

@[expose] public section
namespace CoulombDynamics.Uniform
namespace Stream.Cursor

variable {α β : Type} {s : Stream α} {b B d k j r : ℕ} {x y : List ℕ} {p : List α}

def Dispatch.access (a : Dispatch α) := a.nodes + a.probes + a.scans

theorem Within.access {a : Dispatch α} (h : Within d r a) :
    a.access ≤ 2*d+1+r := by
  obtain ⟨_,_,_⟩ := h
  unfold Dispatch.access
  omega

/-- Mathematical event log, including control and idle events. -/
def reports (B : ℕ) (s : Stream α) : ℕ → ℕ → List (Dispatch α)
  | 0, _ => []
  | j+1, z =>
    if z = 0 then [] else
    let a := dispatch B s z
    a :: reports B s j a.bank

/-- Streaming implementation with one callback per nonterminal dispatch. -/
def serve (B : ℕ) (s : Stream α) (receive : β → Dispatch α → β) :
    ℕ → ℕ → β → β × ℕ
  | 0, z, u => (u,z)
  | j+1, z, u =>
    if z = 0 then (u,0) else
    let a := dispatch B s z
    serve B s receive j a.bank (receive u a)

theorem serve_eq (B : ℕ) (s : Stream α) (receive : β → Dispatch α → β)
    (j z : ℕ) (u : β) :
    serve B s receive j z u =
      ((reports B s j z).foldl receive u,(drive B s (fun _ _ => ()) j z ()).2) := by
  induction j generalizing z u with
  | zero => rfl
  | succ j ih =>
    simp only [serve,reports,drive]
    split
    · rfl
    rw [ih,List.foldl_cons]

theorem Journey.reports_eq (h : Journey s b d x y k p) (hy : y = [])
    (hb : b+1 < B) (hj : k ≤ j) :
    (reports B s j (pack B x)).filterMap Dispatch.out = p ∧
      (reports B s j (pack B x)).length = k := by
  induction h generalizing j with
  | stop =>
    rw [hy,pack]
    cases j <;> simp [reports]
  | @move x o y z k p hx hs he _ ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨hp,hk⟩ := ih hy (j:=j) (by omega)
      have ha := agrees s hs.2 hb
      rw [he] at ha
      rw [reports,ite_eq_right (pack_nonzero hx)]
      simp only [List.filterMap_cons,List.length_cons,ha.1,ha.2,hp,hk]
      cases o <;> simp

theorem reports_within (h : s.Fits r d) (j z : ℕ) :
    ∀ a ∈ reports B s j z, Within d r a := by
  induction j generalizing z with
  | zero => simp [reports]
  | succ j ih =>
    rw [reports]
    split
    · simp
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact within_dispatch h _ _
    exact ih _ _ ha

theorem access_le (l : List (Dispatch α)) (h : ∀ a ∈ l, Within d r a) :
    (l.map Dispatch.access).sum ≤ l.length * (2*d+1+r) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (2*d+1+r)]
    exact Nat.add_le_add (h a (by simp)).access (ih (fun z hz => h z (by simp [hz])))

end Stream.Cursor

namespace Walk

open Stream.Cursor

variable {α β : Type} {n r d : ℕ} {p : List α} (x : Walk n r d p)

def events := reports (radix n r) x.code (fuel n r) 1

def send (receive : β → Dispatch α → β) (u : β) (j : ℕ) :=
  serve (radix n r) x.code receive j 1 u

theorem events_spec :
    x.events.filterMap Dispatch.out = p ∧ x.events.length = x.activeSteps := by
  simpa only [pack,Nat.mul_zero,Nat.add_zero,events] using
    x.traversal.reports_eq rfl (radix_gt n r) x.enough

theorem send_eq (receive : β → Dispatch α → β) (u : β) :
    x.send receive u (fuel n r) = (x.events.foldl receive u,0) := by
  rw [send,serve_eq]
  have he := x.feed_eq (fun _ _ => ()) ()
  rw [feed] at he
  rw [he]
  rfl

theorem send_bank (receive : β → Dispatch α → β) (u : β) (j : ℕ) :
    (x.send receive u j).2 < 2^cursorBits n r d := by
  rw [send,serve_eq]
  exact x.feed_bank (fun _ _ => ()) () j

theorem one_event : ∀ a ∈ x.events, Within d r a :=
  reports_within x.bound.fits _ _

theorem total_access :
    (x.events.map Dispatch.access).sum ≤ (n+1) * (r*(r+2)*(2*d+1+r)) := by
  refine (access_le x.events x.one_event).trans ?_
  rw [x.events_spec.2,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ x.enough

end Walk
end CoulombDynamics.Uniform
