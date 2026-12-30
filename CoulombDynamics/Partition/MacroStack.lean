module

public import CoulombDynamics.Partition.MacroGuard

/-!
# A numerical stack for one read

Descent follows the packed counter alone. Return reconstructs each
parent and uses the previously computed reply. The stack holds no local
stream, program, placement function, or recursively constructed child.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Macro

open Execution CoulombDynamics.Uniform Stream.Cursor

structure Ticket where
  job : Job
  rev : Bool
  pc : ℕ

structure Frame where
  level : ℕ
  request : Ticket

namespace Plan

/-- A call is active only when its entire path from the current frame
is selected and no intermediate cursor has reached an end marker. -/
def select (B : ℕ) : Plan → ℕ → Option Ticket
  | .block _, _ => none
  | .call j b, k => some ⟨j,b,k⟩
  | .append s t, k =>
    if k = 0 then none else
    let i := k%B-1
    let j := k/B
    if j = 0 then none
    else if i = 0 then select B s j
    else if i = 1 then select B t j
    else none

theorem select_guard {P : Job → Prop} {a : Plan} (h : a.Guard P) (B k : ℕ) :
    ∀ t ∈ a.select B k, P t.job ∧ t.pc ≤ k := by
  induction a generalizing k with
  | block x => simp [select]
  | call j b =>
    intro t ht
    obtain rfl : t = ⟨j,b,k⟩ := (Option.mem_some_iff.mp ht).symm
    exact ⟨h,le_rfl⟩
  | append x y hx hy =>
    intro t ht
    have hd := Nat.div_le_self k B
    simp only [select] at ht
    split_ifs at ht <;> try contradiction
    · exact (hx h.1 _ t ht).imp_right (fun e => e.trans hd)
    exact (hy h.2 _ t ht).imp_right (fun e => e.trans hd)

/-- All other recursive answers can be replaced by an arbitrary reply.
The observer needs only the one returned by `select`. -/
theorem fetch_congr (B : ℕ) (r s : Job → Bool → ℕ → Dispatch Line) (a : Plan)
    (k : ℕ) (h : ∀ t ∈ a.select B k, r t.job t.rev t.pc = s t.job t.rev t.pc) :
    a.fetch B r k = a.fetch B s k := by
  induction a generalizing k with
  | block x => rfl
  | call j b => exact h ⟨j,b,k⟩ rfl
  | append x y hx hy =>
    simp only [select] at h
    simp only [fetch,descend]
    split_ifs at h ⊢ <;> first | rfl | rw [hx _ h] | rw [hy _ h]

end Plan

/-- The counter is consumed a digit at a time on the descent. -/
def descendPath (layer : ℕ → Job → Plan) (B : ℕ) : ℕ → Ticket → List Frame
  | 0, _ => []
  | d+1, t =>
    ⟨d,t⟩ :: match ((layer d t.job).orient t.rev).select B t.pc with
      | none => []
      | some w => descendPath layer B d w

def backStep (layer : ℕ → Job → Plan) (B : ℕ) (f : Frame) (y : Dispatch Line) : Dispatch Line :=
  ((layer f.level f.request.job).orient f.request.rev).fetch B (fun _ _ _ => y) f.request.pc

def unwind (layer : ℕ → Job → Plan) (B : ℕ) (l : List Frame) : Dispatch Line :=
  l.foldr (backStep layer B) close

theorem path_length (layer : ℕ → Job → Plan) (B d : ℕ) (t : Ticket) :
    (descendPath layer B d t).length ≤ d := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [descendPath,List.length_cons]
    apply Nat.succ_le_succ
    split
    · exact Nat.zero_le _
    exact ih _

theorem path_eq (layer : ℕ → Job → Plan) (B d : ℕ) (t : Ticket) :
    unwind layer B (descendPath layer B d t) =
      single layer B d t.job t.rev t.pc := by
  induction d generalizing t with
  | zero =>
    rw [single,dispatch]
    split <;> rfl
  | succ d ih =>
    rw [single,descendPath,unwind,List.foldr_cons,backStep]
    apply Plan.fetch_congr
    intro w hw
    rw [show ((layer d t.job).orient t.rev).select B t.pc = some w from hw]
    exact ih w

end CoulombDynamics.Partition.Macro
