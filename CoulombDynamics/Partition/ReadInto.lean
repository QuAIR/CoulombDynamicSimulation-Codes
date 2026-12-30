module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Allocate
public import CoulombDynamics.Partition.FastOutput

/-!
# Reading a parallel Boolean network into selected wires
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Procedure

open Workspace Workspace.Borrow Execution
open scoped Classical

variable {I O D X : Type}

def probe (f : (I ⊕ O) ↪ D) : (I ⊕ O ⊕ X) ↪ (D ⊕ X) :=
  (Equiv.sumAssoc I O X).symm.toEmbedding.trans
    (Function.Embedding.sumMap f (Function.Embedding.refl _))

variable [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]
  (p : Network I O) (f : (I ⊕ O) ↪ D)

def readInto : Procedure D where
  Aux := Parallel.Work p
  program := Program.onWires (probe f) (Code.compile (Parallel.clean p))

variable [DecidableEq D]

theorem readInto_fits {n a b : ℕ} (h : Rate p n a) (hb : Fintype.card O ≤ n * b) :
    (readInto p f).Fits (n * (2*a+b)) (2*a+1) := by
  obtain ⟨hl,hw,hd⟩ := Parallel.clean_bounds h hb
  refine ⟨hw.trans (Nat.mul_le_mul_left n (by omega)),?_,hd.map _⟩
  rw [readInto,Program.length_onWires,Code.length_compile]
  exact hl

variable [Fintype D]

theorem readInto_moves (x y : Bits D) (z : Bits I)
    (hx : ∀ i, x (f (.inl i)) = z i) (h₀ : ∀ j, x (f (.inr j)) = 0)
    (hy : ∀ j, y (f (.inr j)) = p.run z j)
    (h : ∀ a, a ∉ Set.range (fun j => f (.inr j)) → y a = x a) :
    Sends (readInto p f).program (pad D _ x) (pad D _ y) := by
  unfold readInto
  dsimp only
  apply Sends.onWires
  · have hs := Parallel.clean_zero p z
    unfold Moves at hs
    convert hs using 1
    · funext i
      rcases i with i|j|r
      · exact hx i
      · exact h₀ j
      rfl
    funext i
    rcases i with i|j|r
    · have hn : f (.inl i) ∉ Set.range (fun j => f (.inr j)) := by
        rintro ⟨j,hj⟩
        cases f.injective hj
      exact (h _ hn).trans (hx i)
    · exact hy j
    rfl
  rw [rest_eq_iff]
  rintro (i|r) hi
  · apply h
    rintro ⟨j,rfl⟩
    exact hi ⟨.inr (.inl j),rfl⟩
  rfl

theorem readInto_idle (h : p.run 0 = 0) : (readInto p f).Idle := by
  have he : pad D (readInto p f).Aux 0 = 0 := by funext i; cases i <;> rfl
  have hh := readInto_moves p f 0 0 0 (fun _ => rfl) (fun _ => rfl)
    (fun j => (congrFun h j).symm) (fun _ _ => rfl)
  rwa [he] at hh

end CoulombDynamics.Partition.Procedure
