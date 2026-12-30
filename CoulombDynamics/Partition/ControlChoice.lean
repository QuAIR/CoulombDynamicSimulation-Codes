module

public import CoulombDynamics.Partition.Split

/-!
# From a coherent bank of selector words to a split decision
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Execution ColorWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {n m g N Q P S R w : ℕ} {J V σ : Type}

namespace ControlWord

def fan (a : InternalName N Q P) : ℕ := Sum.elim (palette Q) (fun _ => 1) a.1.2

instance fan_neZero [NeZero Q] (a : InternalName N Q P) : NeZero (fan a) := by
  rcases a with ⟨⟨s,i|v⟩,t⟩
  · exact inferInstanceAs (NeZero (palette Q i))
  · exact inferInstanceAs (NeZero 1)

def genuine (a : InternalName N Q P) : Prop := ∃ i, a.1.2 = .inl i

theorem fan_high (hQ : 4 ≤ Q) (a : InternalName N Q P) (h : genuine a) :
    fan a ≤ maxColors Q := by
  obtain ⟨i,hi⟩ := h
  rw [fan,hi]
  exact palette_high hQ i

theorem fan_low (hQ : 4 ≤ Q) (a : InternalName N Q P) (h : genuine a) :
    32 * Q ≤ fan a := by
  obtain ⟨i,hi⟩ := h
  rw [fan,hi]
  exact palette_low hQ i

def colors [NeZero Q] (idx : V ↪ Fin (2*N)) (a : InternalName N Q P) : V → ZMod (fan a) :=
  Seed.actual (fan a) (commonField N Q).index
    ((commonField N Q).address idx (commonField_addresses N Q))
    ((commonField N Q).coefficients (2*Q*P) a.1.1)

theorem colors_node [NeZero Q] (idx : V ↪ Fin (2*N)) (a : Bits (SeedWires N Q P))
    (i : Fin (innerCount Q)) (t : Fin 4) :
    colors idx ((a,.inl i),t) = painting idx i a := rfl

end ControlWord

namespace Window.Layout

open ControlWord

variable (A : Layout N S J V) (z : A.Names Q P)

def atGroup (j : J) : InternalName N Q P :=
  if h : (A.span j).internal N Q then z ⟨j,h⟩ else ((0,.inr true),1)

theorem at_job (j : A.jobs Q) : A.atGroup z j.val = z j := by
  rw [atGroup, dite_eq_left j.property]

def awake (j : J) := (A.span j).internal N Q ∧ (A.atGroup z j).2 = 0

def bill (j : J) := if A.awake z j then A.len j else 0

theorem bill_le (j : J) : A.bill z j ≤ A.len j := by unfold bill; split <;> omega

variable [Fintype J]

theorem total_le : ∑ j, A.bill z j ≤ S :=
  (Finset.sum_le_sum fun j _ => A.bill_le z j).trans A.cells.size

def good (R : ℕ) := ∑ j, A.bill z j ≤ R

def pay (R : ℕ) (j : J) := if A.good z R then A.bill z j else 0

theorem pay_le (R : ℕ) : ∑ j, A.pay z R j ≤ R := by
  by_cases h : A.good z R
  · simpa only [pay,ite_eq_left h] using (show ∑ j, A.bill z j ≤ R from h)
  simp [pay,h]

variable [NeZero Q] (D : System n m g N w σ V)

def colors (j : J) : Fin (A.span j).count → ZMod (fan (A.atGroup z j)) :=
  ControlWord.colors ((A.span j).e.trans D.index) (A.atGroup z j)

def permitted (j : J) :=
  ¬Load.rejected Q ((A.span j).nominal N / fan (A.atGroup z j)) (A.colors z D j)

def run (R : ℕ) (j : J) :=
  A.good z R ∧ A.awake z j ∧ genuine (A.atGroup z j) ∧ A.permitted z D j

def splitAt (hQ : 4 ≤ Q) (R : ℕ) : Split A Q R where
  pay := A.pay z R
  run := A.run z D R
  fan j := ControlWord.fan (A.atGroup z j)
  nz _ := inferInstance
  color := A.colors z D
  budget := A.pay_le z R
  full j h := by rw [pay,ite_eq_left h.1,bill,ite_eq_left h.2.1]
  large _ h := h.2.1.1
  upper _ h := fan_high hQ _ h.2.2.1
  lower _ h := fan_low hQ _ h.2.2.1
  accepted _ h := h.2.2.2

theorem splitAt_base (hQ : 4 ≤ Q) (R : ℕ) (j : J) (hr : A.run z D R j) :
    (A.splitAt z D hQ R).base j = A.cells.base (A.bill z) j := by
  have ha : A.pay z R = A.bill z := funext fun i => ite_eq_left hr.1
  exact congrArg (fun f => A.cells.base f j) ha

end Window.Layout

end CoulombDynamics.Partition