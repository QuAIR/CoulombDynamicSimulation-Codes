module

public import CoulombDynamics.Workspace.Borrow.Sweep
public import CoulombDynamics.Workspace.Borrow.Hadamard

/-!
# A reversible exchange reduction on two complete words

On clean scratch the data path is XOR, prefix scan, controlled pivot
reduction, then inverse scan. Equal words execute no pivot reduction.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution

variable {w : ℕ}

abbrev Bus (w : ℕ) := Fin w ⊕ Fin w ⊕ Fin (w+1)

def associate (w : ℕ) := (Equiv.sumAssoc (Fin w) (Fin w) (Fin (w+1))).toEmbedding

theorem reassociate {q : Code (Pair w ⊕ Fin (w+1))} {x y d : Word w} {z : Word (w+1)}
    (h : Moves q (Sum.elim (Sum.elim x d) z) (Sum.elim (Sum.elim y d) z)) :
    Moves (Code.onWires (associate w) q) (triple x d z) (triple y d z) := by
  apply Moves.onWires
  · convert h using 1 <;> funext j <;> rcases j with (j|j)|j <;> rfl
  rw [rest_eq_iff]
  intro j hj
  exact False.elim (hj ((Equiv.sumAssoc (Fin w) (Fin w) (Fin (w+1))).surjective j))

def xorWord (w : ℕ) : Code (Bus w) := load Source.wire

theorem xorWord_moves (x y : Word w) (z : Word (w+1)) :
    Moves (xorWord w) (triple x y z) (triple x (x+y) z) := by
  rw [add_comm x y]
  exact load_sends Source.wire x y z

def prepare (t : Fin w) : Code (Bus w) :=
  xorWord w ++
  Code.onWires Function.Embedding.inr (scan (0 : Word w) w) ++
  Code.onWires (associate w) (dispatch (reduce t)) ++
  Code.onWires Function.Embedding.inr (Code.inverse (scan (0 : Word w) w))

theorem prepare_cost (t : Fin w) : (prepare t).length ≤ 125*w^2 + 86*w + 2 := by
  have h₁ := dispatch_length _ (reduce_length t)
  simp only [prepare, xorWord, List.length_append, Code.length_onWires, Code.length_inverse,
    load_length, Fintype.card_fin, scan_length _ le_rfl]
  linarith

theorem prepare_active (t : Fin w) (x y : Word w) (i : Fin w) (hi : IsFirst (x+y) i) :
    Moves (prepare t) (triple x y 0) (triple (reduced t i x (x+y)) (x+y) 0) := by
  have h₁ := scan_moves 0 (x+y) le_rfl
  have h₂ := dispatch_active (reduce t) hi (reduce_moves t i x (x+y))
  exact (((xorWord_moves x y 0).append (h₁.right x)).append (reassociate h₂)).append
    (h₁.inverse.right _)

theorem prepare_equal (t : Fin w) (x : Word w) :
    Moves (prepare t) (triple x x 0) (triple x 0 0) := by
  have he : x + x = 0 := by
    funext i
    change x i + x i = 0
    simpa using bit_involution 0 (x i)
  have h₀ := xorWord_moves x x 0
  rw [he] at h₀
  have h₁ := scan_moves (0 : Word w) 0 le_rfl
  have h₂ := dispatch_idle (reduce t) (Sum.elim x 0)
  exact ((h₀.append (h₁.right x)).append (reassociate h₂)).append (h₁.inverse.right x)

def reversedBit {W : Type} [DecidableEq W] (t : W) (z : Bits W) : Bits W :=
  Function.update z t (flipBit (z t))

@[simp] theorem reversedBit_twice {W : Type} [DecidableEq W] (t : W) :
    Function.Involutive (reversedBit t) := by
  intro z
  simp [reversedBit]

theorem prepare_unequal (t : Fin w) (x y : Word w) (hxy : x ≠ y) :
    ∃ u d : Word w, Moves (prepare t) (triple x y 0) (triple u d 0) ∧
      Moves (prepare t) (triple y x 0) (reversedBit (.inl t) (triple u d 0)) := by
  have he : x + (x+y) = y := by
    rw [← add_assoc, add_comm (x+x)]
    exact funext fun i => (add_assoc (y i) (x i) (x i)).symm.trans
      (bit_involution (y i) (x i))
  have hn : x + y ≠ 0 := fun h => hxy (by rwa [h, add_zero] at he)
  obtain ⟨i,hi⟩ := isFirst_exists hn
  refine ⟨_,_,prepare_active t x y i hi,?_⟩
  have hr := prepare_active t y x i (by rwa [add_comm])
  rw [add_comm y x] at hr
  have hu : reduced t i y (x+y) = Function.update (reduced t i x (x+y)) t
      (flipBit (reduced t i x (x+y) t)) := by
    simpa only [he] using reduced_flip t i x (x+y) hi.1
  rw [hu] at hr
  convert hr using 1
  funext j
  rcases j with j|j
  · by_cases hj : j = t <;> simp [reversedBit, triple, hj]
  simp [reversedBit, triple]

end CoulombDynamics.Workspace.Borrow
