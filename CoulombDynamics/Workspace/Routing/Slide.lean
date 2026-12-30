module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Glide

/-!
# A cyclic translation controlled by binary digits

The shift is synthesized as a sum of powers of two, with all scratch
returned between the digits. The number of gates is linear in the
array length even when the length is not a power of two.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow Fin.NatCast

variable {n m w : ℕ} {X I : Type} [Fintype X] [DecidableEq X]
  [Fintype I] [Address I] [NeZero n] (g : Fin w → Guard X m)

def digitStep (I : Type) [Fintype I] [Address I] (i : Fin w) :
    Code (ControlledWires (Fin n × I) X m) :=
  (g i).control (glide I ((2^i.val : ℕ) : Fin n))

def slide (n : ℕ) [NeZero n] (I : Type) [Fintype I] [Address I] :
    Code (ControlledWires (Fin n × I) X m) := sweep (digitStep g I)

theorem digitStep_length (I : Type) [Fintype I] [Address I] (i : Fin w) :
    (digitStep (n:=n) g I i).length ≤ 4*m+2+30*n*Fintype.card I := by
  refine ((g i).control_length _).trans ?_
  have h := glide_length I (((2^i.val : ℕ) : Fin n))
  nlinarith

theorem slide_length (n : ℕ) [NeZero n] (I : Type) [Fintype I] [Address I] :
    (slide g n I).length ≤ w*(4*m+2+30*n*Fintype.card I) := by
  refine (flatMap_cost _ (digitStep_length (n:=n) g I) (Address.entries _)).trans_eq ?_
  simp

def amount (z : Bits X) (i : Fin w) := ((g i).bit z).val * 2^i.val

def shiftWord (z : Bits X) : Word w := fun i => (g i).bit z

variable [DecidableEq I]

theorem digitStep_moves (i : Fin w) (z : Bits X) (x : Fin n → Bits I) :
    Moves (digitStep g I i) (triple (Function.uncurry x) z 0)
      (triple (Function.uncurry (fun j => x (j + (amount g z i : Fin n)))) z 0) := by
  by_cases h : (g i).bit z = 1
  · rw [amount,h,Fin.val_one,one_mul]
    exact (g i).active z h (glide_moves _ _)
  have hh : (g i).bit z = 0 := by revert h; generalize (g i).bit z = b; fin_cases b <;> decide
  have he : (↑(amount g z i) : Fin n) = 0 := by
    rw [amount,hh,Fin.val_zero,zero_mul]
    rfl
  simp only [he,add_zero]
  exact (g i).idle z h _ _

theorem slide_list (l : List (Fin w)) (z : Bits X) (x : Fin n → Bits I) :
    Moves (sequential (digitStep g I) l) (triple (Function.uncurry x) z 0)
      (triple (Function.uncurry (fun j => x (j + ((l.map (amount g z)).sum : Fin n)))) z 0) := by
  induction l generalizing x with
  | nil =>
    have he : ((([].map (amount g z)).sum : ℕ) : Fin n) = 0 := rfl
    rw [he]
    simp [sequential]
  | cons i l ih =>
    have he : ∀ a b : ℕ, (↑(a+b) : Fin n) = (b : Fin n) + (a : Fin n) := by
      intro a b
      apply Fin.ext
      change (a+b) % n = (b%n+a%n) % n
      rw [Nat.add_comm a b,← Nat.add_mod]
    rw [sequential,List.flatMap_cons,List.map_cons,List.sum_cons,he]
    simp only [← add_assoc]
    exact (digitStep_moves g i z x).append (ih _)

theorem slide_moves (z : Bits X) (x : Fin n → Bits I) :
    Moves (slide g n I) (triple (Function.uncurry x) z 0)
      (triple (Function.uncurry (fun j => x (j + (value (shiftWord g z) : Fin n)))) z 0) := by
  have he : ((Address.entries _).map (amount g z)).sum = value (shiftWord g z) := by
    rw [value_eq_sum]
    simp [shiftWord]
    rfl
  rw [← he]
  exact slide_list g _ _ _

end CoulombDynamics.Workspace.Routing
