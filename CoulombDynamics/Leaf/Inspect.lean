module

public import CoulombDynamics.Leaf.ScriptBit

/-!
# Predicates on the final script state

A zero polar numerator disables a move. The independent ticket
comparison and phase code use the final product with no additional
floating-point approximation.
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

variable {s j u : ℕ}

def active (I J : Type) (n : ℕ) : Condition (Regs I J n) :=
  (Condition.eq (total I J n).scale.num 0).compl

def acceptTicket (n s : ℕ) (y : Expr (I ⊕ J)) : Condition (Regs I J n) :=
  Condition.lt (liftExpr n y) ((total I J n).count s)

def resultBit (n : ℕ) (x : Condition (I ⊕ J)) : Condition (Regs I J n) :=
  ⟨liftExpr n x.term⟩

def bill (n s u : ℕ) := 102*(192*(n+1)^2)+15*s+2*u+4540

theorem total_le (I J : Type) (h : j ≤ n) :
    (total I J j).width ≤ 192*(n+1)^2 :=
  (total_width _ _ _).trans (by gcongr)

theorem active_cost (I J : Type) (h : j ≤ n) :
    (active I J j).term.weight ≤ bill n s u := by
  have hw := total_le I J h
  have hv := (total I J j).scale.num_le
  simp only [active,Condition.compl,Condition.eq,choose,equal,Expr.ge,weight_branch,
    Expr.weight_zero,weight_one,PolarExpr.width,bill] at hw ⊢
  omega

theorem ticket_cost {y : Expr (I ⊕ J)} (h : j ≤ n) (hy : y.weight ≤ u) :
    (acceptTicket j s y).term.weight ≤ bill n s u := by
  have hw := total_le I J h
  have hv := (total I J j).count_weight s
  have hf : (liftExpr j y).weight ≤ 2*y.weight := weight_plug _ (t:=1) (fun _ => le_rfl) _
  simp only [acceptTicket,Condition.lt,Expr.lt,weight_branch,Expr.weight_zero,weight_one,bill]
  omega

theorem bit_cost {x : Condition (I ⊕ J)} (hx : x.term.weight ≤ u) (j n s : ℕ) :
    (resultBit j x).term.weight ≤ bill n s u := by
  have hf : (resultBit j x).term.weight ≤ 2*x.term.weight :=
    weight_plug _ (t:=1) (fun _ => le_rfl) _
  unfold bill
  omega

theorem code_cost (I J : Type) (h : j ≤ n) :
    ((total I J j).code s).weight ≤ bill n s u := by
  have hw := total_le I J h
  have hv := (total I J j).code_weight s
  unfold bill
  omega

theorem Run.active_eval (h : Run k σ c r t p) :
    (active I J c.length).holds (state σ c r c.length) ↔ p.scale ≠ 0 := by
  rw [← h.total_read,active,Condition.holds_compl,Condition.holds_eq,eval_zero]
  change _ ↔ Fraction.value _ _ ≠ 0
  rw [Fraction.value,div_ne_zero_iff]
  simp only [Int.cast_ne_zero]
  exact ⟨fun he => ⟨he,(Fraction.positive _ _).ne'⟩,And.left⟩

theorem Run.final_eval (h : Run k σ c r t p) (x : Expr (I ⊕ J)) :
    eval (state σ c r c.length) (liftExpr c.length x) = eval (Sum.elim σ t) x := by
  rw [liftExpr,eval_plug]
  simp only [eval_var,h.state_read]

theorem Run.ticket_eval (h : Run k σ c r t p) {y : Expr (I ⊕ J)}
    (hy : eval (Sum.elim σ t) y = j) :
    (acceptTicket c.length s y).holds (state σ c r c.length) ↔ j < p.count s := by
  rw [acceptTicket,Condition.holds_lt,h.final_eval,hy,PolarExpr.count_eval,h.total_read]
  exact Int.ofNat_lt

theorem Run.bit_eval (h : Run k σ c r t p) (x : Condition (I ⊕ J)) :
    (resultBit c.length x).holds (state σ c r c.length) ↔ x.holds (Sum.elim σ t) := by
  simp only [Condition.holds,resultBit,h.final_eval]

end Script
end CoulombDynamics.Leaf
