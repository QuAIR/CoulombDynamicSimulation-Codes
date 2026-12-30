module

public import CoulombDynamics.Workspace.Borrow.ReadRows

/-!
# Building prefix indices in the original coarse-charge slots

A source slot initially contains a nonnegative integer code. Replace
it in place by the inclusive sum of one plus that code. The zero
prefix is implicit and the sentinel is the final slot. No additional
source column is allocated. The original code is still available
from two adjacent slots by subtraction.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor.Overlay

open CoulombDynamics.Uniform.Machine

abbrev Bank (s : ℕ) := Fin s → ℕ

inductive Reg
  | left | right
  deriving DecidableEq, Fintype

def combine : Reg → Expr Reg
  | .left => .binary .add (.get .left) (.binary .add (.get .right) (.lit 1))
  | .right => .get .right

def recover : Reg → Expr Reg
  | .left => .binary .sub (.binary .sub (.get .right) (.get .left)) (.lit 1)
  | .right => .get .right

def args (a b : ℕ) : Reg → ℕ
  | .left => a
  | .right => b

def pairTick (F : Reg → Expr Reg) (w a b : ℕ) :=
  tick F (Uniform.Machine.width F w) (args a b) .left

variable {s w a b k : ℕ} {d : Fin s → ℕ} {x : Bank s}

theorem pairTick_eq (F : Reg → Expr Reg) (ha : a ≤ 2^w) (hb : b ≤ 2^w) :
    pairTick F w a b = step F (args a b) .left := by
  rw [pairTick,tick_eq _ (by intro i; cases i <;> assumption)]

def column (x : Bank s) : ℕ → ℕ
  | 0 => 0
  | j+1 => if h : j < s then x ⟨j,h⟩ else 0

@[simp] theorem here (i : Fin s) : column x (i.val+1) = x i := by simp [column]

def write (w : ℕ) (x : Bank s) (k : ℕ) : Bank s :=
  if h : k < s then
    let i : Fin s := ⟨k,h⟩
    Function.update x i (pairTick combine w (column x k) (x i))
  else x

def lookup (w : ℕ) (x : Bank s) (i : Fin s) :=
  pairTick recover w (column x i.val) (x i)

/-- Denotation of the single-bank loop after `k` iterations. -/
def after (w : ℕ) (x : Bank s) : ℕ → Bank s
  | 0 => x
  | k+1 => write w (after w x k) k

structure Phase (w : ℕ) (x : Bank s) (d : Fin s → ℕ) (k : ℕ) : Prop where
  written : ∀ i : Fin s, i.val < k → after w x k i = Uniform.offset d (i.val+1)
  unread : ∀ i : Fin s, k ≤ i.val → after w x k i = x i

theorem Phase.previous (h : Phase w x d k) (hk : k ≤ s) :
    column (after w x k) k = Uniform.offset d k := by
  cases k with
  | zero => simp [column]
  | succ k =>
    rw [column,dite_eq_left (show k < s from hk)]
    exact h.written _ (Nat.lt_succ_self k)

theorem write_here (hx : ∀ i, d i = x i+1) (hd : (∑ i, d i) ≤ 2^w)
    (h : Phase w x d k) (hk : k < s) :
    after w x (k+1) ⟨k,hk⟩ = Uniform.offset d (k+1) := by
  let i : Fin s := ⟨k,hk⟩
  have hi := (offset_column d).limit hd k hk.le
  have hj := Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [hx] at hj
  have hu : x i ≤ 2^w := by omega
  rw [after,write,dite_eq_left hk]
  rw [Function.update_self,h.previous hk.le,h.unread i le_rfl,pairTick_eq _ hi hu,
    Uniform.offset_next d i,hx]
  rfl

theorem phase (hx : ∀ i, d i = x i+1) (hd : (∑ i, d i) ≤ 2^w) (hk : k ≤ s) :
    Phase w x d k := by
  induction k with
  | zero => exact ⟨by intros; omega,fun _ _ => rfl⟩
  | succ k ih =>
    have hk' : k < s := hk
    specialize ih hk'.le
    constructor
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|he
      · rw [after,write,dite_eq_left hk']
        exact (Function.update_of_ne (show i ≠ ⟨k,hk'⟩ from fun h => he.ne (congrArg Fin.val h)) _ _).trans (ih.written i he)
      have hi' : i = ⟨k,hk'⟩ := Fin.ext he
      subst i
      exact write_here hx hd ih hk'
    intro i hi
    rw [after,write,dite_eq_left hk']
    have he : i ≠ ⟨k,hk'⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    exact (Function.update_of_ne he _ _).trans (ih.unread i (by omega))

theorem built (hx : ∀ i, d i = x i+1) (hd : (∑ i, d i) ≤ 2^w) :
    Column d (column (after w x s)) := by
  have h := phase hx hd (k:=s) le_rfl
  have he (i : ℕ) (hi : i ≤ s) : column (after w x s) i = Uniform.offset d i := by
    cases i with
    | zero => simp [column]
    | succ i =>
      rw [column,dite_eq_left (show i < s from hi)]
      exact h.written ⟨i,hi⟩ hi
  exact ⟨rfl,fun i => by rw [he _ i.isLt,he _ i.isLt.le,Uniform.offset_next]⟩

theorem preserved (hx : ∀ i, d i = x i+1) (hd : (∑ i, d i) ≤ 2^w) (i : Fin s) :
    lookup w (after w x s) i = x i := by
  have h := built hx hd
  have h₁ := h.limit hd _ i.isLt.le
  have h₂ := h.limit hd _ i.isLt
  rw [here] at h₂
  rw [lookup,pairTick_eq _ h₁ h₂]
  change after w x s i - column (after w x s) i.val - 1 = _
  rw [← here (x:=after w x s) i,h.next,hx]
  omega

end CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor.Overlay
