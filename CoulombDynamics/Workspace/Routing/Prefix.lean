module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Level

/-!
# A reversible inclusive scan with arbitrary destination contents

Every pair of inputs at every level has its own copy of the binary
operation. The schedule uses only disjoint parallel gates. Reversing the
level list clears all intermediate arrays after copying out the result.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

set_option synthInstance.maxSize 2048

open Execution Borrow Function.Embedding

variable {D A : Type} [Fintype D] [Address D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A]

def live : (D ⊕ A) ↪ (D ⊕ D ⊕ A) := sumMap (Function.Embedding.refl _) inr

def save : (D ⊕ D) ↪ (D ⊕ D ⊕ A) := sumMap (Function.Embedding.refl _) inl

def xorPass (p : Code (D ⊕ A)) : Code (D ⊕ D ⊕ A) :=
  Code.onWires live p ++ Code.onWires save (copyRows D) ++ Code.inverse (Code.onWires live p)

omit [Address A] in
theorem xorPass_moves {p : Code (D ⊕ A)} {x y : Bits D} {v : Bits A}
    (h : Moves p (Sum.elim x 0) (Sum.elim y v)) (z : Bits D) :
    Moves (xorPass p) (triple x z 0) (triple x (z+y) 0) := by
  have hm (a : Bits D) : Moves (Code.onWires live p) (triple x a 0) (triple y a v) := by
    apply Moves.onWires
    · convert h using 1 <;> funext j <;> cases j <;> rfl
    rw [rest_eq_iff]
    rintro (i|i|i) hi
    · exact False.elim (hi ⟨.inl i,rfl⟩)
    · rfl
    exact False.elim (hi ⟨.inr i,rfl⟩)
  refine ((hm z).append ?_).append (hm _).inverse
  apply Moves.onWires
  · convert copyRows_moves y z using 1 <;> funext j <;> cases j <;> rfl
  rw [rest_eq_iff]
  rintro (i|i|i) hi
  · rfl
  · exact False.elim (hi ⟨.inr i,rfl⟩)
  rfl

omit [DecidableEq D] [DecidableEq A] [Fintype A] [Address A] in
theorem xorPass_length (p : Code (D ⊕ A)) :
    (xorPass p).length = 2*p.length + Fintype.card D := by
  simp [xorPass,copyRows_length]; omega

omit [Fintype A] [Address A] in
theorem xorPass_depth {p : Code (D ⊕ A)} {d : ℕ} (h : RunsIn (Code.compile p) d) :
    RunsIn (Code.compile (xorPass p)) (2*d+1) := by
  rw [xorPass,Code.compile_append,Code.compile_append,Code.compile_onWires,Code.compile_onWires]
  have hm : RunsIn (Code.compile (Code.onWires live p)) d := by
    rw [Code.compile_onWires]
    exact h.map _
  exact (((h.map _).serial ((copyRows_depth D).map _)).serial (reverse_depth hm)).weaken (by omega)

variable (p : Network (A ⊕ A) A) {n k : ℕ} [NeZero n]

abbrev PrefixWires (n k : ℕ) :=
  Block n A ⊕ Block n A ⊕ Fin (steps k).length × LevelBank p n

instance instDecidableEqPrefixWires (n k : ℕ) :
    DecidableEq (PrefixWires p n k) :=
  inferInstanceAs (DecidableEq (Block n A ⊕ Block n A ⊕ Fin (steps k).length × LevelBank p n))

def prefixCircuit (n k : ℕ) [NeZero n] : Code (PrefixWires p n k) :=
  xorPass (levels p n (steps k))

theorem prefix_moves
    (h : ∀ a b c, joint p (joint p a b) c = joint p a (joint p b c))
    (hn : n ≤ 2^k) (x : Fin n → Bits A) (y : Bits (Block n A)) :
    Moves (prefixCircuit p n k) (triple (Function.uncurry x) y 0)
      (triple (Function.uncurry x) (y + Function.uncurry (inclusive (joint p) x)) 0) := by
  obtain ⟨v,hv⟩ := levels_moves p (steps k) x
  rw [scan_inclusive h x hn] at hv
  exact xorPass_moves hv y

theorem prefix_length (n k : ℕ) [NeZero n] :
    (prefixCircuit p n k).length ≤ 2*(k*(n*(2*p.cost + 5*Fintype.card A))) + n*Fintype.card A := by
  have h := levels_length p n (steps k)
  replace h := h.trans_eq (congrArg (fun d => d * (n * (2*p.cost + 5*Fintype.card A)))
    (steps_length k))
  rw [prefixCircuit,xorPass_length]
  simp only [Block,Fintype.card_prod,Fintype.card_fin]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h) le_rfl

theorem prefix_depth (n k : ℕ) [NeZero n] :
    RunsIn (Code.compile (prefixCircuit p n k)) (2*(k*(2*p.cost + Fintype.card A + 4))+1) :=
  (xorPass_depth (levels_depth p n (steps k))).weaken (by rw [steps_length])

omit [Address A] in
theorem prefix_wires (n k : ℕ) :
    Fintype.card (PrefixWires p n k) = 2*n*Fintype.card A + k*(n*(3*Fintype.card A+p.memory)) := by
  simp only [PrefixWires,Block,LevelBank,LocalAux,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_sum,steps_length,Network.memory]
  ring

end CoulombDynamics.Workspace.Routing
