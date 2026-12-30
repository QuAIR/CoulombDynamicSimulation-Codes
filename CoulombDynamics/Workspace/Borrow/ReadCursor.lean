module

public import CoulombDynamics.Workspace.Borrow.ReadSource
public import CoulombDynamics.Uniform.MachineCost

/-!
# Compiled inverse prefix lookup

Each round makes exactly one read from the cumulative-count column.
The request is clamped to the sentinel index before the read. The
comparison still uses the unclamped candidate, so a large candidate
cannot masquerade as a valid index. The controller uses fixed register
banks and a single external input port.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor

open CoulombDynamics.Uniform.Machine

inductive Reg
  | limit | target | jump | answer | port
  deriving DecidableEq, Fintype

abbrev Formula := Expr Reg
abbrev State := Reg → ℕ

def state (s x t a y : ℕ) : State
  | .limit => s
  | .target => x
  | .jump => 2^t
  | .answer => a
  | .port => y

def half : Formula := .binary .div (.get .jump) (.lit 2)

def trial : Formula := .binary .add (.get .answer) half

def beyond : Formula := .binary .lt (.get .limit) trial

def request : Reg → Formula
  | .port => .select beyond (.get .limit) trial
  | i => .get i

def advance : Reg → Formula
  | .jump => half
  | .answer => .select beyond (.get .answer)
      (.select (.binary .lt (.get .target) (.get .port)) (.get .answer) trial)
  | .port => .lit 0
  | i => .get i

def finish : Reg → Formula
  | .target => .binary .sub (.get .target) (.get .port)
  | i => .get i

def exec (F : Reg → Formula) (w : ℕ) := tick F (Uniform.Machine.width F w)

variable {table : ℕ → ℕ} {s w x t a y : ℕ}

def read (table : ℕ → ℕ) (i : Reg) (v : State) : State
  | .port => table (v i)
  | j => v j

def round (table : ℕ → ℕ) (w : ℕ) (v : State) : State :=
  exec advance w (read table .port (exec request w v))

def Range (s w : ℕ) (table : ℕ → ℕ) := ∀ j ≤ s, table j ≤ 2^w

structure Good (s x t a w : ℕ) : Prop where
  limit : s ≤ 2^w
  target : x ≤ 2^w
  answer : a ≤ s
  jump : a+2^t ≤ 2^w

theorem Good.banks (h : Good s x t a w) (hy : y ≤ 2^w) :
    ∀ i, state s x t a y i ≤ 2^w := by
  have := h.limit
  have := h.target
  have := h.answer
  have := h.jump
  intro i
  cases i <;> simp only [state] <;> omega

theorem ask (h : Good s x (t+1) a w) :
    exec request w (state s x (t+1) a 0) =
      state s x (t+1) a (min s (a+2^t)) := by
  rw [exec,tick_eq _ (h.banks (Nat.zero_le _))]
  funext i
  cases i <;> simp [step,request,state,Expr.eval,Op.eval,beyond,trial,half,pow_succ]
  split_ifs <;> omega

theorem selected (table : ℕ → ℕ) (h : Good s x (t+1) a w) :
    read table .port (exec request w (state s x (t+1) a 0)) =
      state s x (t+1) a (table (min s (a+2^t))) := by
  rw [ask h]
  funext i
  cases i <;> rfl

def update (s : ℕ) (table : ℕ → ℕ) (x t a : ℕ) :=
  if preceding s table x (a+2^t) then a+2^t else a

theorem single (hr : Range s w table) (h : Good s x (t+1) a w) :
    round table w (state s x (t+1) a 0) =
      state s x t (update s table x t a) 0 := by
  rw [round,selected _ h,exec,tick_eq _ (h.banks (hr _ (min_le_left _ _)))]
  funext i
  cases i <;> simp [step,advance,state,Expr.eval,Op.eval,beyond,trial,half,pow_succ,
    update,preceding]
  by_cases hj : a+2^t ≤ s
  · rw [min_eq_right hj]
    by_cases hx : table (a+2^t) ≤ x
    · simp [hj,hx,hx.not_gt]
    simp [hj,hx,Nat.lt_of_not_ge hx]
  simp [hj]

theorem Good.next (table : ℕ → ℕ) (h : Good s x (t+1) a w) :
    Good s x t (update s table x t a) w := by
  have hs := h.answer
  have hj := h.jump
  rw [pow_succ] at hj
  refine ⟨h.limit,h.target,?_,?_⟩
  · unfold update preceding
    split_ifs <;> first | omega | contradiction
  unfold update
  split <;> omega

theorem run (hr : Range s w table) (h : Good s x t a w) :
    (round table w)^[t] (state s x t a 0) =
      state s x 0 (search (preceding s table x) t a) 0 ∧
    Good s x 0 (search (preceding s table x) t a) w := by
  induction t generalizing a with
  | zero => exact ⟨rfl,h⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply,single hr h,search]
    exact ih (h.next table)

/-- Every external request, including intermediate requests, is in range. -/
theorem queries (hr : Range s w table) (h : Good s x t a w) {k : ℕ} (hk : k < t) :
    let v := (round table w)^[k] (state s x t a 0)
    (∀ i, v i ≤ 2^w) ∧ (exec request w v) .port ≤ s ∧
    (∀ i, read table .port (exec request w v) i ≤ 2^w) := by
  induction t generalizing k a with
  | zero => omega
  | succ t ih =>
    cases k with
    | zero =>
      dsimp only [Function.iterate_zero_apply]
      rw [selected table h,ask h]
      exact ⟨h.banks (Nat.zero_le _),min_le_left _ _,h.banks (hr _ (min_le_left _ _))⟩
    | succ k =>
      rw [Function.iterate_succ_apply,single hr h]
      exact ih (h.next table) (by omega)

end CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor
