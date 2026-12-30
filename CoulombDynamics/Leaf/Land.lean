module

public import CoulombDynamics.Leaf.Strike
public import CoulombDynamics.Leaf.Quantity

/-!
# Writing a computed collision into the cache

The selected pair and slot are fixed at this stage. The electron
test controls the second momentum update. Every other transfer slot
and every snapshot register is copied.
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
namespace Walk
variable {I : Type} {m q k a b : ℕ}
  {σ : I → ℤ} {c d : Script I (Register q)} {U W : Walk m (Position q)}
  {x : Position q → Lattice} {r : Reel m} {z : Memo q}

namespace Land

variable (i : Fin q) (e : Pair q) (t : Condition (Wire I q)) (p : ImpactExpr (Wire I q))

def move (j : Position q) (l : Fin 3) :=
  vector I j l + ((if j = e.1 then p.shift l else 0)
    - (if j = e.2 then t.int (p.shift l) 0 else 0))

def step : Update I (Register q) where
  write
    | .inl (j,l) => move e t p j l
    | .inr (.inl (j,true)) =>
      if j = i then p.index.term else var (.inr (.inr (.inl (j,true))))
    | .inr (.inl (j,false)) => var (.inr (.inr (.inl (j,false))))
    | .inr (.inr l) => var (.inr (.inr (.inr l)))
  factor := p.polar

variable {pair : Bool} {y : Impact m}

theorem move_eval (ht : t.holds (Sum.elim σ (store x r z)) ↔ pair)
    (hp : p.Matches (Sum.elim σ (store x r z)) y) (j : Position q) (l : Fin 3) :
    eval (Sum.elim σ (store x r z)) (move e t p j l) = displace x e pair y.shift j l := by
  have hs : eval (Sum.elim σ (store x r z)) (p.shift l) = y.shift l := congrFun hp.1 l
  by_cases h₁ : j = e.1 <;> by_cases h₂ : j = e.2 <;> cases pair <;>
    simp [move,displace,impulse,h₁,h₂,ht,hs] <;> split <;> simp [ht,hs]

theorem next (ht : t.holds (Sum.elim σ (store x r z)) ↔ pair)
    (hp : p.Matches (Sum.elim σ (store x r z)) y) :
    (step i e t p).next σ (store x r z) =
      store (displace x e pair y.shift)
        (Function.update r i.val ((r i.val).1,y.index)) z := by
  funext v
  rcases v with (⟨j,l⟩|⟨j,b⟩|l)
  · exact move_eval e t p ht hp j l
  · by_cases h : j = i
    · subst j
      cases b
      · simp [Update.next,step,transfer,store]
      · simp only [Update.next,step,transfer,ite_true]
        rw [Natural.read,hp.2.1]
        simp [store]
    · have hv := Fin.val_ne_of_ne h
      cases b <;> simp [Update.next,step,transfer,store,h,hv]
  · rfl

theorem bounded (ht : t.term.weight ≤ a) (hp : p.width ≤ b) :
    (step i e t p).Bounded (a+2*b+12) := by
  unfold ImpactExpr.width at hp
  constructor
  · rintro (⟨j,l⟩|⟨j,c⟩|l)
    · have h := le_span p.shift l
      simp only [step,move,vector,weight_add,weight_sub,weight_var,Condition.int,choose]
      split_ifs <;> simp only [weight_branch,weight_one,Expr.weight_zero] <;> omega
    · cases c
      · change 1 ≤ _
        omega
      · simp only [step]
        split <;> first | omega | (rw [weight_var]; omega)
    · change 1 ≤ _
      omega
  · change p.polar.width ≤ _
    omega

end Land
end Walk
end CoulombDynamics.Leaf
