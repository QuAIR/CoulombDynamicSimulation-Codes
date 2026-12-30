module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Register

/-!
# An integer energy snapshot

The sum uses three coordinates of every cached position. It is
computed before multiplication by the kinetic coefficient, so
the snapshot itself is an integer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame CoulombDynamics.Execution
open scoped Classical


namespace Expr

variable {I α : Type} {b n : ℕ}

def addFin : (n : ℕ) → (Fin n → Expr I) → Expr I
  | 0, _ => 0
  | n+1, f => addFin n (fun i => f i.castSucc) + f (Fin.last n)

theorem addFin_eval (r : I → ℤ) (f : Fin n → Expr I) :
    eval r (addFin n f) = ∑ i, eval r (f i) := by
  induction n with
  | zero => simp [addFin]
  | succ n ih => rw [addFin,eval_add,ih,Fin.sum_univ_castSucc]

theorem addFin_weight (f : Fin n → Expr I) (h : ∀ i, (f i).weight ≤ b) :
    (addFin n f).weight ≤ 1+n*(b+1) := by
  induction n with
  | zero => simp [addFin]
  | succ n ih =>
    rw [addFin,weight_add,Nat.succ_mul n]
    have ht := ih (fun i => f i.castSucc) (fun i => h _)
    have hr := h (Fin.last n)
    omega

variable [Fintype α] [Address α]

def sumAll (f : α → Expr I) := addFin (Fintype.card α) (f ∘ (Address.number α).symm)

theorem sumAll_eval (r : I → ℤ) (f : α → Expr I) :
    eval r (sumAll f) = ∑ i, eval r (f i) := by
  rw [sumAll,addFin_eval]
  exact Equiv.sum_comp (Address.number α).symm (fun i => eval r (f i))

theorem sumAll_weight (f : α → Expr I) (h : ∀ i, (f i).weight ≤ b) :
    (sumAll f).weight ≤ 1+Fintype.card α*(b+1) :=
  addFin_weight _ (fun _ => h _)

end Expr

open CoulombDynamics.Leaf.Expr
namespace Walk
variable {I : Type} {m q k a b : ℕ}
  {σ : I → ℤ} {c d : Script I (Register q)} {U W : Walk m (Position q)}
  {x : Position q → Lattice} {r : Reel m} {z : Memo q}

abbrev Wire (I : Type) (q : ℕ) := I ⊕ Register q

def vector (I : Type) (i : Position q) : XYZ.Vec (Wire I q) :=
  fun j => var (.inr (.inl (i,j)))

def measure (I : Type) (q : ℕ) : Expr (Wire I q) :=
  sumAll fun i : Position q => sumAll fun j : Fin 3 => vector I i j * vector I i j

@[simp] theorem vector_eval (i : Position q) (j : Fin 3) :
    eval (Sum.elim σ (store x r z)) (vector I i j) = x i j := rfl

theorem measure_eval :
    eval (Sum.elim σ (store x r z)) (measure I q) = (quantity x:ℤ) := by
  simp [measure,sumAll_eval,quantity,← pow_two]

def measureCost (q : ℕ) := 1 + Fintype.card (Position q) * 14

theorem measure_weight (I : Type) (q : ℕ) : (measure I q).weight ≤ measureCost q := by
  apply sumAll_weight (b:=13)
  intro i
  simpa only [Fintype.card_fin] using
    sumAll_weight (b:=3) (fun j : Fin 3 => vector I i j * vector I i j) (fun _ => le_rfl)

end Walk
end CoulombDynamics.Leaf
