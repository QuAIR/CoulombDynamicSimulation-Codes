module

public import CoulombDynamics.Uniform.Stream.PortRun
public import CoulombDynamics.Uniform.Stream.Accounting

/-!
# An output at every nonterminal visit

A numerical port is queried once per step. Empty events produce a
designated padding instruction. The callback receives one word even
when an entire subtree is empty. An enlarged radix and fuel limit can
be chosen before the true volume is known. Neither changes the number
of steps taken before the zero cursor.
-/

@[expose] public section

namespace CoulombDynamics.Uniform.Paced

open CoulombDynamics.Uniform.Stream Stream.Cursor Walk

variable {α β : Type} {n v r d : ℕ} {s : Stream α} {p : List α}

def item (idle : α) (e : Dispatch α) : α := e.out.getD idle

/-- The streaming loop. The cursor is the only persistent producer state. -/
def send (port : Port s) (B : ℕ) (idle : α) (consume : β → α → β) :
    ℕ → ℕ → β → β × ℕ
  | 0,z,u => (u,z)
  | j+1,z,u =>
    if z = 0 then (u,0) else
    let e := port.read B z
    send port B idle consume j e.bank (consume u (item idle e))

def run (port : Port s) (B : ℕ) (idle : α) (consume : β → α → β) (j : ℕ) (u : β) :=
  send port B idle consume j 1 u

theorem send_eq (port : Port s) (B : ℕ) (idle : α) (consume : β → α → β)
    (j z : ℕ) (u : β) :
    send port B idle consume j z u =
      serve B s (fun a e => consume a (item idle e)) j z u := by
  induction j generalizing z u with
  | zero => rfl
  | succ j ih => simp only [send,serve,Port.read_eq,ih]

theorem reports_take (s : Stream α) (B m j z : ℕ) (hj : j ≤ m) :
    reports B s j z = (reports B s m z).take j := by
  induction j generalizing m z with
  | zero => simp [reports]
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [reports]
      split
      · simp
      rw [List.take_succ_cons,ih m _ (Nat.le_of_succ_le_succ hj)]

variable (x : Walk n r d p) (hv : n ≤ v)

/-- The event trace is a mathematical specification of the producer. -/
def logEntries := (x.mono hv (le_refl r) (le_refl d)).events

def tape (idle : α) := (logEntries x hv).map (item idle)

theorem erase : (logEntries x hv).filterMap Dispatch.out = p :=
  (x.mono hv (le_refl r) (le_refl d)).events_spec.1

theorem count : (logEntries x hv).length = x.activeSteps :=
  (x.mono hv (le_refl r) (le_refl d)).events_spec.2

@[simp] theorem length (idle : α) : (tape x hv idle).length = x.activeSteps := by
  rw [tape,List.length_map,count]

theorem length_le (idle : α) : (tape x hv idle).length ≤ 2*((n+1)*r)+p.length :=
  (length x hv idle).le.trans x.activeSteps_le

theorem length_load (y : Walk n r r p) (idle : α) : (tape y hv idle).length ≤ y.load := by
  rw [length,Walk.load,y.events_spec.2]
  omega

variable (port : Port x.code) (idle : α) (consume : β → α → β) (u : β)

theorem completed :
    run port (radix v r) idle consume (fuel v r) u =
      ((tape x hv idle).foldl consume u,0) := by
  rw [run,send_eq,tape,List.foldl_map]
  exact (x.mono hv (le_refl r) (le_refl d)).send_eq _ _

theorem delivered (j : ℕ) (hj : j ≤ fuel v r) :
    (run port (radix v r) idle consume j u).1 =
      ((tape x hv idle).take j).foldl consume u := by
  rw [run,send_eq,serve_eq,reports_take _ _ _ _ _ hj,tape,← List.map_take,List.foldl_map]
  rfl

include hv in
theorem bounded (j : ℕ) :
    (run port (radix v r) idle consume j u).2 < 2^cursorBits v r d := by
  rw [run,send_eq]
  exact (x.mono hv (le_refl r) (le_refl d)).send_bank _ _ _

include hv in
theorem active (j : ℕ) :
    (run port (radix v r) idle consume j u).2 ≠ 0 ↔ j < x.activeSteps := by
  rw [run,send_eq,serve_eq]
  exact (x.mono hv (le_refl r) (le_refl d)).active_iff (fun _ _ => ()) () j

theorem price (B z : ℕ) : (port.read B z).access ≤ 2*d+1+r := by
  rw [Port.read_eq]
  exact (within_dispatch x.bound.fits _ _).access

/-- Each live event gives the next item directly, even across empty loops. -/
theorem latency (j : ℕ) (hj : j < x.activeSteps) :
    let z := (run port (radix v r) idle consume j u).2
    z ≠ 0 ∧ z < 2^cursorBits v r d ∧
      (port.read (radix v r) z).access ≤ 2*d+1+r ∧
      (tape x hv idle)[j]? = some (item idle (port.read (radix v r) z)) := by
  refine ⟨(active x hv port idle consume u j).2 hj,bounded x hv port idle consume u j,
    price x port _ _,?_⟩
  have h : j < fuel v r := hj.trans_le (x.mono hv (le_refl r) (le_refl d)).enough
  rw [run,send_eq,serve_eq,Port.read_eq,tape,List.getElem?_map]
  have step (s : Stream α) (B j k z : ℕ) (hle : j < k)
      (hz : (drive B s (fun _ _ => ()) j z ()).2 ≠ 0) :
      (reports B s k z)[j]? = some (dispatch B s (drive B s (fun _ _ => ()) j z ()).2) := by
    induction j generalizing k z with
    | zero =>
      cases k with
      | zero => omega
      | succ k =>
        simp only [drive] at hz
        simp [drive,reports,hz]
    | succ j ih =>
      cases k with
      | zero => omega
      | succ k =>
        rw [drive] at hz ⊢
        split at hz
        · exact False.elim (hz rfl)
        next hn =>
          simp only [reports,ite_eq_right hn,List.getElem?_cons_succ]
          exact ih k _ (by omega) hz
  rw [show logEntries x hv = reports (radix v r) x.code (fuel v r) 1 from rfl,
    step x.code (radix v r) j (fuel v r) 1 h ((x.mono hv (le_refl r) (le_refl d)).active_iff (fun _ _ => ()) () j |>.2 hj)]
  rfl

section Marks

/-- In a return-time schedule the outer option records a traversal
event. The inner option is a genuine time marker and must be preserved. -/
def mark (f : α → β) (pad : β) (e : Dispatch (Option α)) : Option β :=
  match e.out with
  | none => some pad
  | some a => a.map f

/-- Omit the time markers, retaining every empty traversal step. -/
def slot (e : Dispatch (Option α)) : Option (Option α) :=
  match e.out with
  | none => some none
  | some none => none
  | some (some a) => some (some a)

theorem slots (t : List (Dispatch (Option α))) :
    (t.filterMap slot).filterMap id = (t.filterMap Dispatch.out).filterMap id := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    cases h : e.out with
    | none =>
      simp [slot,h] at ih ⊢
      exact ih
    | some a => cases a <;> simp [slot,h] at ih ⊢ <;> exact ih

theorem strip (t : List (Dispatch (Option α))) (f : α → β) (pad : β) :
    (t.map (mark f pad)).filterMap id =
      (t.filterMap slot).map (fun a => (a.map f).getD pad) := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    cases h : e.out with
    | none =>
      simp [slot,mark,h] at ih ⊢
      exact ih
    | some a => cases a <;> simp [slot,mark,h] at ih ⊢ <;> exact ih

theorem markers (t : List (Dispatch (Option α))) (f : α → β) (pad : β) :
    (t.map (mark f pad)).countP Option.isNone =
      (t.filterMap Dispatch.out).countP Option.isNone := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    cases h : e.out with
    | none => simp [mark,h,ih]
    | some a => cases a <;> simp [mark,h,ih]

theorem strip_append (t u : List (Dispatch (Option α))) (f : α → β) (pad : β) :
    ((t++u).map (mark f pad)).filterMap id =
      (t.map (mark f pad)).filterMap id ++ (u.map (mark f pad)).filterMap id := by
  rw [List.map_append,List.filterMap_append]

end Marks

end CoulombDynamics.Uniform.Paced
