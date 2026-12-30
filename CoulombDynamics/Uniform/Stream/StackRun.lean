module

public import CoulombDynamics.Uniform.Stream.StackBank
public import CoulombDynamics.Uniform.Stream.TapePrice

/-!
# Running an entire postorder action tape through the fixed bank
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Rotation.Interpreter.Bank

open Formula

variable {w b : ℕ} {p : List Action} {t : List Fraction} {x y : Fraction}

def advance (w : ℕ) (s : List Fraction) (i : Action) : List Fraction :=
  match i,s with
  | .push n,t => Fraction.literal n :: t
  | .neg,x::t => compute w .neg x x :: t
  | .abs,x::t => compute w .abs x x :: t
  | .inv,x::t => compute w .inv x x :: t
  | .add,y::x::t => compute w .add x y :: t
  | .mul,y::x::t => compute w .mul x y :: t
  | _,_ => []

theorem advance_eq (i : Action) (ht : small w t) : advance w t i = step t i := by
  cases i <;> rcases t with _|⟨v,_|⟨u,t⟩⟩ <;> try rfl
  all_goals
    have hv := ht v List.mem_cons_self
    first
    | have hu := ht u (List.mem_cons_of_mem _ List.mem_cons_self)
      simp [advance,step,compute_eq _ hu hv,compute_eq _ hv hv,result]
    | simp [advance,step,compute_eq _ hv hv,result]

theorem fold_eq (h : Safe w t p) : p.foldl (advance w) t = p.foldl step t := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    rw [List.foldl_cons,List.foldl_cons,advance_eq i (show small w t from h 0)]
    exact ih (fun j => h (j+1))

def evaluate (w : ℕ) (f : Formula) : Fraction :=
  (f.emit.foldl (advance w) []).headD (.literal 0)

theorem evaluate_eq {f : Formula} (h : f.cost ≤ w) : evaluate w f = execute f := by
  rw [evaluate,fold_eq (f.safe (by simp [small]) h)]
  rfl

def charge : Action → ℕ
  | .push _ => 1
  | .neg => Machine.instructions (code .neg) 1 + 1
  | .abs => Machine.instructions (code .abs) 1 + 1
  | .inv => Machine.instructions (code .inv) 1 + 1
  | .add => Machine.instructions (code .add) 1 + 1
  | .mul => Machine.instructions (code .mul) 1 + 1

theorem charge_le (i : Action) : charge i ≤ commands+1 := by
  cases i with
  | push => exact Nat.succ_le_succ (Nat.zero_le _)
  | neg => exact Nat.succ_le_succ (fee .neg 0).1
  | abs => exact Nat.succ_le_succ (fee .abs 0).1
  | inv => exact Nat.succ_le_succ (fee .inv 0).1
  | add => exact Nat.succ_le_succ (fee .add 0).1
  | mul => exact Nat.succ_le_succ (fee .mul 0).1

theorem total (p : List Action) : (p.map charge).sum ≤ p.length*(commands+1) := by
  induction p with
  | nil => simp
  | cons i p ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (commands+1)]
    exact Nat.add_le_add (charge_le _) ih

theorem stats {f : Formula} (h : f.cost ≤ w) (a : Kind) (j : ℕ) :
    (f.emit.map charge).sum ≤ w*(commands+1) ∧
    let t := (f.emit.take j).foldl (advance w) []
    small w t ∧ storage t + Machine.storage (code a) w ≤ w*(2*w+3)+commands*(w+1) := by
  have hs : Safe w [] f.emit := f.safe (by simp [small]) h
  have hp : Safe w [] (f.emit.take j) := by
    intro k
    rw [List.take_take]
    exact hs _
  refine ⟨(total _).trans (Nat.mul_le_mul_right _ (f.length_emit.trans h)),?_⟩
  rw [fold_eq hp]
  exact ⟨hs j,Nat.add_le_add ((storage_le (hs j)).trans (Nat.mul_le_mul_right _
    (((Formula.run f).2.2 j).2.trans h))) (fee a w).2⟩

end CoulombDynamics.Uniform.Rotation.Interpreter.Bank
