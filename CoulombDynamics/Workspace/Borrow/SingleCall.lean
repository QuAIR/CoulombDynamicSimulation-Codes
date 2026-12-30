module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Front
public import CoulombDynamics.Workspace.Borrow.Visible

/-!
# One complete outer-color call

The fixed outer wires are the original records, a seed register and
small reusable scratch space. The child gets its entire zero register
from disjoint idle pairs. All switches, loans and inverses are charged.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {n k h a m w : ℕ} {D X J R α β : Type}

def alongside {W U V : Type} (f : U ↪ W) (g : V ↪ W) (h : Apart f g) : U ⊕ V ↪ W where
  toFun := Sum.elim f g
  inj' := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (f.injective he)
    · exact False.elim (h _ _ he)
    · exact False.elim (h _ _ he.symm)
    exact congrArg Sum.inr (g.injective he)

variable (p : Fin k × Bool ↪ Fin n) (l : Fin h ↪ Fin k)
  (e : Fin a ≃ D) (j : J ↪ Fin n) (hj : Apart j (subpairs p l))

def bankFor (X : Type) (m w : ℕ) : Bank (Fin h) (FrontWires n D X m w a) a :=
  recordsBank (subpairs p l) e (inr.trans inr)

include hj in
theorem bankFor_avoids (X : Type) (m w : ℕ) :
    (bankFor p l e X m w).Avoids (visibleAt j D X (FrontPool m w a)) := by
  constructor
  · rintro i (⟨k,d⟩|x) (b|b) he
    · exact hj k (i,false) (congrArg Prod.fst (Sum.inl.inj he))
    · exact hj k (i,true) (congrArg Prod.fst (Sum.inl.inj he))
    · cases he
    · cases he
  rintro (⟨k,d⟩|x) b he <;> cases he

variable (t : Fin a) (u : R ↪ Fin h)

def link (X : Type) (m w : ℕ) (hj : Apart j (subpairs p l)) :
    LocalBus J D X ⊕ R ↪ FrontWires n D X m w a :=
  alongside (visibleAt j D X (FrontPool m w a)) (u.trans ((bankFor p l e X m w).outputs t))
    (fun i b => (bankFor_avoids p l e j hj X m w).1 (u b) i (.inl t))

variable [Fintype D] [Address D] [DecidableEq D] [Fintype X] [DecidableEq X]
  (s : Fin k → Routing.Guard X m)

def call (w : ℕ) (q : Program (LocalBus J D X ⊕ R)) : Program (FrontWires n D X m w a) :=
  sandwich (Code.compile (frontCode p D w a s))
    ((bankFor p l e X m w).invoke t (link p l e j t u X m w hj) q)

def callOverhead (k h m w a : ℕ) :=
  2*(w*k*Routing.fuseCost m w (2*a)) + 2*(h*(125*a^2 + 86*a + 4))

omit [DecidableEq D] in
theorem call_length (w : ℕ) (q : Program (LocalBus J D X ⊕ R)) :
    (call p l e j hj t u s w q).length ≤ callOverhead k h m w a + q.length := by
  have hc : Fintype.card D = a := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  rw [call,sandwich_length,Code.length_compile]
  refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (front_length p D w a s))
    (Bank.invoke_cost _ _ _ q)).trans_eq ?_
  rw [hc,Fintype.card_fin,callOverhead]
  omega

variable [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (c : α ↪ Bits D) (r : β ↪ Bits X)

theorem call_clean {k₀ : ℕ} (p₀ : Fin k₀ × Bool ↪ Fin n) (hk : k < 2^w)
    (covered : ∀ z i, ∃ j, ∀ b, p (arrangement r D s hk z (l i),b) = p₀ (j,b))
    {V : β → Matrix (J → α) (J → α) ℂ}
    {U : β → Matrix (Fin n → α) (Fin n → α) ℂ}
    (hv : ∀ z, Localizes (j.trans (liftPairs p (arrangement r D s hk z)).toEmbedding)
      (V z) (U z))
    {q : Program (LocalBus J D X ⊕ R)} {η : ℝ}
    (hq : ‖Program.eval q * encode ((visible J c r).trans (pad _ R)) -
      encode ((visible J c r).trans (pad _ R)) * blockDiagonal V‖ ≤ η) :
    Clean (start c r n m w a) (SeedPaired p₀) (call p l e j hj t u s w q)
      (blockDiagonal U) η := by
  intro ψ hp
  let ρ := liftPairs p ∘ arrangement r D s hk
  let f := link p l e j t u X m w hj
  let B := bankFor p l e X m w
  have h := visible_restriction j (FrontPool m w a) c r ρ hv
  have hu : B.Supplies t (inr.trans f) := fun b => Or.inl ⟨u b,rfl⟩
  have hh := B.invoke_bound t f hq (bankFor_avoids p l e j hj X m w) hu
    (h.valid ψ) (fun i => negative_lifted p e (FrontPool m w a) c r l (arrangement r D s hk) i
      (by
        intro z x
        obtain ⟨j,hj⟩ := covered z i
        rw [hj,hj]
        exact hp z j x))
    (scratch_seeded (subpairs p l) e (FrontPool m w a) c r ρ inr ψ)
  change Fermion.ampNorm (_ - place (visibleAt j D X (FrontPool m w a)) _ *ᵥ
    (encode (seeded (FrontPool m w a) c r ρ) *ᵥ ψ)) ≤ _ at hh
  rw [ampNorm_encode,mulVec_mulVec _ (place _ _),h.place_eval,← mulVec_mulVec] at hh
  have hm (φ : (Fin n → α) × β → ℂ) :
      Program.eval (Code.compile (frontCode p D w a s)) *ᵥ (encode (start c r n m w a) *ᵥ φ) =
        encode (routed p c r a s hk) *ᵥ φ := by
    rw [mulVec_mulVec,front_eval p c r a s hk]
  rw [Execution.residual,call,sandwich_error,hm,hm]
  exact hh

end CoulombDynamics.Workspace.Borrow
