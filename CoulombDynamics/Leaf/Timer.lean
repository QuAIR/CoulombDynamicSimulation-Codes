module

public import CoulombDynamics.Leaf.WholeTape

/-!
# Countdown storage and static enabling bits

The timer bank contains one row for each potential order.
Column j holds the countdown at the j-th control of that row.
Only the triangle strictly below the diagonal is queried.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Leaf.Formula CoulombDynamics.Leaf.Expr
namespace Timer

abbrev Pins (D : Type) (q : ℕ) := D ⊕ Fin q × Fin q

variable {X : Type*} {D : Type} {q J a b j k w : ℕ} {x : X → Bits D}
  {P : X → Pattern (Position q) J q}

def state (x : X → Bits D) (P : X → Pattern (Position q) J q)
    (j : ℕ) (s : X) : Pins D q → ℤ
  | .inl i => bits (x s) i
  | .inr (d,i) => if i.val < d.val ∧ i.val < j then (P s).countdown d.val i.val else 0

def copy (x : X → Bits D) (P : X → Pattern (Position q) J q) (j : ℕ) :
    Bus (state x P j) 1 x :=
  fun i => Flag.bit (i:=.inl i) (fun _ => rfl)

theorem small (x : X → Bits D) (P : X → Pattern (Position q) J q)
    (j : ℕ) (s : X) (hq : q ≤ 2^k) : Small k (state x P j s) := by
  rintro (i|⟨d,i⟩)
  · exact small_bits (x s) k i
  · simp only [state]
    split
    · rw [Int.natAbs_natCast]
      exact ((P s).countdown_le _ _).trans (d.isLt.le.trans hq)
    · simp

def read (x : X → Bits D) (P : X → Pattern (Position q) J q)
    {d l : ℕ} (hd : d < q) (hl : l < d) (hj : l < j) :
    NatField (state x P j) 5 (fun s => (P s).countdown d l) := by
  let i : Pins D q := .inr (⟨d,hd⟩,⟨l,hl.trans hd⟩)
  refine (Integer.read (state x P j) i).nat.congr ?_
  intro s
  simp [i,state,hl,hj]

def timers (x : X → Bits D) (P : X → Pattern (Position q) J q) :
    Walk.Timers (state x P q) 17 P :=
  fun d hd l hl => (read x P (d:=d) (l:=l) hd hl (hl.trans hd)).eq (NatField.small _ 0 le_rfl)

def updateCost (q b : ℕ) := Walk.Survey.choiceCost q b + 40

def compute (h : Walk.Readable (state x P j) b P)
    {d : ℕ} (hd : d < q) (hj : j < d) :
    NatField (state x P j) (updateCost q b) (fun s => (P s).countdown d j) := by
  cases j with
  | zero =>
    have hi : q-(d+1) < q := by omega
    exact (Walk.Survey.choice h hi hd).mono
      (show _ ≤ updateCost q b by unfold updateCost; omega)
  | succ j =>
    have hi : q-d+j < q := by omega
    have hk : d-(j+1) < q := by omega
    have hu := Walk.Survey.choice h hi hk
    have hv := read x P hd (l:=j) (by omega) (Nat.lt_succ_self j)
    have hg := NatField.choose (hv.eq (NatField.small _ 0 le_rfl)) hu
      (hv.sub (NatField.small _ 1 le_rfl))
    refine (hg.mono ?_).congr ?_
    · unfold updateCost; omega
    · intro s
      by_cases he : (P s).countdown d j = 0 <;> simp [Pattern.countdown,he]

end Timer
end CoulombDynamics.Leaf
