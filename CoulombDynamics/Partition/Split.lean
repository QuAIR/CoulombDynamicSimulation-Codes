module

public import CoulombDynamics.Partition.Layout

/-!
# A ragged split and its child layout

A selected parent reserves its full width, including cells that will
not be sent to any child. This implements the capacity test before
looking at the palette or the rejection bit.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open ColorWord Execution
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {n m g N w Q P S R W : ℕ} {J V σ : Type} {ξ T : ℝ}

structure Split [Fintype J] (A : Layout N S J V) (Q R : ℕ) where
  pay : J → ℕ
  run : J → Prop
  fan : J → ℕ
  nz : ∀ j, NeZero (fan j)
  color : ∀ j, Fin (A.span j).count → ZMod (fan j)
  budget : ∑ j, pay j ≤ R
  full : ∀ j, run j → pay j = A.len j
  large : ∀ j, run j → (A.span j).internal N Q
  upper : ∀ j, run j → fan j ≤ maxColors Q
  lower : ∀ j, run j → 32 * Q ≤ fan j
  accepted : ∀ j, run j →
    ¬Load.rejected Q ((A.span j).nominal N / fan j) (color j)

attribute [instance] Split.nz

namespace Split

variable [Fintype J] {A : Layout N S J V} (F : Split A Q R)

abbrev Next := Children F.run F.fan

def span (x : F.Next) := (A.span x.1.val).bucket (F.color x.1.val) x.2

theorem span_len (x : F.Next) :
    (F.span x).slots N = A.len x.1.val / F.fan x.1.val :=
  (A.span x.1.val).bucket_slots (F.color x.1.val) x.2 N

theorem fits (hQ : 4 ≤ Q) (j : J) (hr : F.run j) : F.fan j ≤ A.len j := by
  refine (F.upper j hr).trans (le_trans ?_ (((A.span j).large_iff N Q).mp (F.large j hr)))
  exact Nat.le_mul_of_pos_left _ (by positivity)

def blocks (hQ : 4 ≤ Q) : Blocks R (fun x => (F.span x).slots N) :=
  A.cells.divide F.pay F.run F.fan F.budget F.full (F.fits hQ) F.span_len

def base (j : J) := A.cells.base F.pay j

theorem end_le (j : J) (hr : F.run j) : F.base j + A.len j ≤ R := by
  rw [← F.full j hr]
  exact (A.cells.end_le F.pay j).trans F.budget

theorem start_formula (hQ : 4 ≤ Q) (x : F.Next) :
    (F.blocks hQ).start x = F.base x.1.val + x.2.val * (A.len x.1.val / F.fan x.1.val) :=
  rfl

variable {D : System n m g N w σ V}

theorem valid (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ)
    (h : A.Valid D Q P W ξ T) (x : F.Next) : D.Valid (F.span x) Q P ξ T := by
  exact (h.proper _).bucket hQ hξ (F.large _ x.1.property) _
    (F.upper _ x.1.property) (F.accepted _ x.1.property) _

def child (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ) (h : A.Valid D Q P W ξ T) :
    Layout N R F.Next V where
  span := F.span
  cells := F.blocks hQ
  fits x := (F.valid hQ hξ h x).fits

theorem child_valid (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ) (h : A.Valid D Q P W ξ T) :
    (F.child hQ hξ h).Valid D Q P (W/(32*Q)) ξ T := by
  refine ⟨F.valid hQ hξ h, fun x => ?_⟩
  change (F.span x).slots N ≤ _
  rw [F.span_len]
  exact (Nat.div_le_div_right (h.size x.1.val)).trans
    (Nat.div_le_div_left (F.lower _ x.1.property) (by positivity))

def restrict (D : System n m g N w σ V) (x : A.States D) :
    ∀ j : F.Next, D.Data (F.span j) :=
  fun j => D.project _ (F.color j.1.val) j.2 (x j.1.val)

abbrev Held := {j // ¬F.run j}

def hold (D : System n m g N w σ V) (x : A.States D) :
    ∀ j : F.Held, D.Data (A.span j.val) := fun j => x j.val

end Split

end CoulombDynamics.Partition.Window