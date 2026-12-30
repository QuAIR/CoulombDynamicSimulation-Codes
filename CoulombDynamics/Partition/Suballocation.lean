module

public import CoulombDynamics.Partition.PackedPrefix

/-!
# Division of an active reservation into physical color intervals
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution Finset
open scoped Classical

variable {J : Type} {S R : ℕ} {L : J → ℕ}

abbrev Children (run : J → Prop) (b : J → ℕ) :=
  Σ j : Subtype run, ZMod (b j.val)

def endOffset (u i : ℕ) := i * u + u

theorem endOffset_le {u i j : ℕ} (h : i < j) : endOffset u i ≤ j * u := by
  rw [endOffset,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

theorem subinterval_le {l b : ℕ} [NeZero b] (i : ZMod b) :
    endOffset (l/b) i.val ≤ l :=
  (endOffset_le (ZMod.val_lt i)).trans (Nat.mul_div_le _ _)

namespace Blocks

variable [Fintype J] (B : Blocks S L) (a : J → ℕ)
  (run : J → Prop) (b : J → ℕ) [∀ j, NeZero (b j)]

def nextStart (x : Children run b) :=
  B.base a x.1.val + x.2.val * (L x.1.val / b x.1.val)

theorem next_end (x : Children run b) :
    B.nextStart a run b x + L x.1.val / b x.1.val ≤ B.base a x.1.val + L x.1.val := by
  rw [nextStart,Nat.add_assoc]
  exact Nat.add_le_add_left (subinterval_le x.2) _

/-- The length function is supplied separately, so this constructor also
works when the child request's length is known by a propositional equality. -/
def divide (hR : ∑ j, a j ≤ R) (ha : ∀ j, run j → a j = L j)
    (hp : ∀ j, run j → b j ≤ L j) {M : Children run b → ℕ}
    (hM : ∀ x, M x = L x.1.val / b x.1.val) : Blocks R M where
  start := B.nextStart a run b
  positive x := by
    rw [hM x]
    exact Nat.div_pos (hp _ x.1.property) (NeZero.pos _)
  fits x := by
    rw [hM x]
    apply (B.next_end a run b x).trans
    rw [← ha _ x.1.property]
    exact (B.end_le a x.1.val).trans hR
  apart x y hxy := by
    rw [hM x, hM y]
    by_cases h : x.1 = y.1
    · rcases x with ⟨j,i⟩
      rcases y with ⟨k,t⟩
      change j = k at h
      subst k
      have hi : i.val ≠ t.val := fun he =>
        hxy (congrArg (Sigma.mk j) (ZMod.val_injective _ he))
      dsimp only [nextStart]
      rcases lt_or_gt_of_ne hi with h|h
      · left
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left (endOffset_le h) _
      · right
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left (endOffset_le h) _
    have hne : x.1.val ≠ y.1.val := mt Subtype.ext h
    have hx := B.next_end a run b x
    have hy := B.next_end a run b y
    have hs := B.separate a hne
    rw [ha _ x.1.property,ha _ y.1.property] at hs
    unfold nextStart at *
    omega

end Blocks

end CoulombDynamics.Partition.Window