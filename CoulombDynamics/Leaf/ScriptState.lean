module

public import CoulombDynamics.Leaf.FactorLog
public import CoulombDynamics.Leaf.ScriptPrefix

/-!
# Exact loop register contents

The mutable bank follows the physical walk. A distinct six-word
cell is reserved for each emitted factor. Future cells start at zero
and past cells are copied unchanged.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr
namespace Script

variable {I J : Type} {σ : I → ℤ} {r t : J → ℤ} {p : Polar}
    {k n b : ℕ} {c : Script I J}

abbrev Regs (I J : Type) (n : ℕ) := (I ⊕ J) ⊕ (Fin n × FactorCell)

def base (σ : I → ℤ) (c : Script I J) (r : J → ℤ) (n : ℕ) :=
  Sum.elim σ (before σ c r n).1

def state (σ : I → ℤ) (c : Script I J) (r : J → ℤ) (n : ℕ) :
    Regs I J c.length → ℤ :=
  Sum.elim (base σ c r n) fun (i,a) =>
    if i.val < n then eval (base σ c r i.val) ((c.get i).factor.store a) else 0

def liftExpr (n : ℕ) (x : Expr (I ⊕ J)) : Expr (Regs I J n) :=
  plug (fun i => var (.inl i)) x

def moves (c : Script I J) : Updates (Regs I J c.length) c.length := fun i =>
  Sum.elim (Sum.elim (fun a => var (.inl (.inl a)))
    (fun j => liftExpr c.length ((c.get i).write j))) fun (l,a) =>
      if l = i then liftExpr c.length ((c.get i).factor.store a) else var (.inr (l,a))

theorem initial : state σ c r 0 = Sum.elim (Sum.elim σ r) 0 := by
  funext j
  rcases j with (i|⟨i,a⟩) <;> simp [state,base]

theorem lift_eval (x : Expr (I ⊕ J)) :
    eval (state σ c r n) (liftExpr c.length x) = eval (base σ c r n) x := by
  rw [liftExpr,eval_plug]
  rfl

theorem transfer_moves (i : Fin c.length) :
    transfer (moves c i) (state σ c r i.val) = state σ c r (i.val+1) := by
  funext j
  rcases j with ((a|a)|⟨l,a⟩)
  · rfl
  · change eval _ (liftExpr c.length ((c.get i).write a)) = _
    rw [lift_eval]
    simp only [state,base,Sum.elim_inl,Sum.elim_inr,before_succ i.isLt,applyStep]
    rfl
  · by_cases h : l = i
    · subst l
      simp [transfer,moves,state,base,liftExpr]
    · have he : l.val < i.val+1 ↔ l.val < i.val := by
        have hh := Fin.val_ne_of_ne h
        omega
      simp only [transfer,moves,Sum.elim_inr,ite_eq_right h,eval_var,state,he]

theorem base_small (hσ : Small k σ) (hr : Run k σ c r t p) (n : ℕ) :
    Small k (base σ c r n) := by
  rintro (i|j)
  · exact hσ i
  · exact hr.before_small n j

theorem state_small (hσ : Small k σ) (hr : Run k σ c r t p) (hc : Fits c n b) (l : ℕ) :
    Small ((k+1)*(b+1)) (state σ c r l) := by
  rintro (j|⟨i,a⟩)
  · exact (base_small hσ hr l j).trans (Nat.pow_le_pow_right (by decide)
      ((Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))
  · simp only [state,Sum.elim_inr]
    split
    · refine (height (base_small hσ hr i.val) _).trans (height_mono ?_)
      exact ((PolarExpr.store_weight _ _).trans
        (hc.steps _ (List.get_mem _ _)).factor).trans (Nat.le_succ _)
    · simp

theorem move_weight (hc : Fits c n b) (i : Fin c.length) (j : Regs I J c.length) :
    (moves c i j).weight ≤ 2*b+1 := by
  have hu := hc.steps (c.get i) (List.get_mem _ _)
  have hl (x : Expr (I ⊕ J)) (h : x.weight ≤ b) :
      (liftExpr c.length x).weight ≤ 2*b+1 := by
    exact (weight_plug _ (t:=1) (fun _ => le_rfl) _).trans
      ((Nat.mul_le_mul_left 2 h).trans (Nat.le_succ _))
  rcases j with ((a|a)|⟨l,a⟩)
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · exact hl _ (hu.write a)
  · simp only [moves,Sum.elim_inr]
    split
    · exact hl _ (((c.get i).factor.store_weight a).trans hu.factor)
    · exact Nat.succ_le_succ (Nat.zero_le _)

end Script
end CoulombDynamics.Leaf
