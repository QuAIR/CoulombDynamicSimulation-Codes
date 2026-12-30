module

public import CoulombDynamics.Workspace.Routing.Postorder
public import CoulombDynamics.Uniform.Machine

/-!
# Three-register cursor for a contiguous partition segment
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Routing.Segment.Cursor

open CoulombDynamics.Uniform.Machine

inductive Reg
  | base | width | rank
  deriving DecidableEq, Fintype

abbrev State := Reg → ℕ
abbrev Formula := Expr Reg

def input {n : ℕ} (u : Segment n) (j : ℕ) : State
  | .base => u.base
  | .width => u.width
  | .rank => j

def half : Formula := .binary .div (.get .width) (.lit 2)

def lower : Formula := .binary .sub half (.lit 1)

def leftWord : Reg → Formula
  | .width => half
  | r => .get r

def rightWord : Reg → Formula
  | .base => .binary .add (.get .base) half
  | .width => .binary .sub (.get .width) half
  | .rank => .binary .sub (.get .rank) lower

def code (r : Reg) : Formula :=
  .select (.binary .lt (.get .rank) lower) (leftWord r)
    (.select (.binary .lt (.get .rank) (.binary .sub (.get .width) (.lit 2)))
      (rightWord r) (.get r))

variable {n k j : ℕ} (u : Segment n)

theorem step_left (h : j < u.width/2-1) : step code (input u j) = input u.left j := by
  funext r
  cases r <;> simp [step,Expr.eval,Op.eval,code,lower,half,h,leftWord,input,left]

theorem step_right (h : u.width/2-1 ≤ j) (h' : j < u.width-2) :
    step code (input u j) = input u.right (j-(u.width/2-1)) := by
  funext r
  cases r <;> simp [step,Expr.eval,Op.eval,code,lower,half,h.not_gt,h',rightWord,input,right]

theorem step_end (h : u.width-2 ≤ j) : step code (input u j) = input u j := by
  have h' : ¬j < u.width/2-1 := by omega
  funext r
  cases r <;> simp [step,Expr.eval,Op.eval,code,lower,half,h.not_gt,h',input]

theorem result (k j : ℕ) :
    ∃ q ≤ j, (step code)^[k] (input u j) = input (locate k u j) q := by
  induction k generalizing u j with
  | zero => exact ⟨j,le_rfl,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply,locate]
    by_cases hl : j < u.width/2-1
    · rw [ite_eq_left hl,step_left _ hl]
      exact ih _ _
    rw [ite_eq_right hl]
    by_cases hr : j < u.width-2
    · rw [ite_eq_left hr,step_right _ (by omega) hr]
      obtain ⟨q,hq,he⟩ := ih u.right (j-(u.width/2-1))
      exact ⟨q,by omega,he⟩
    have he (m : ℕ) : (step code)^[m] (input u j) = input u j := by
      induction m with
      | zero => rfl
      | succ m hm => rw [Function.iterate_succ_apply,step_end _ (by omega),hm]
    rw [ite_eq_right hr,step_end _ (by omega),he]
    exact ⟨j,le_rfl,rfl⟩

theorem bounded (h : n ≤ 2^k) (hj : j ≤ n) :
    Bounded code (input u j) k k := by
  intro t _ r
  obtain ⟨q,hq,he⟩ := result u t j
  rw [he]
  have := (locate t u j).inside
  cases r <;> simp only [input] <;> omega

theorem position (h : n ≤ 2^k) (hj : j < (nodes k (full n)).length) :
    let x := (step code)^[k] (input (full n) j)
    x .base = (nodes k (full n))[j].base ∧
    x .width = (nodes k (full n))[j].width ∧
    Bounded code (input (full n) j) k k := by
  have hj' : j < n-1 := by rwa [count (full n) h] at hj
  obtain ⟨q,hq,he⟩ := result (full n) k j
  dsimp only
  rw [he,get_node _ h hj]
  exact ⟨rfl,rfl,bounded _ h (by omega)⟩

end CoulombDynamics.Workspace.Routing.Segment.Cursor
