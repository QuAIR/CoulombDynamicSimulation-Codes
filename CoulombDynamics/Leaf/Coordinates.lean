module

public import CoulombDynamics.Leaf.Condition
public import CoulombDynamics.Leaf.Event

/-!
# Three-coordinate integer instructions

The axis instruction chooses the first maximal absolute coordinate,
including ties. Dynamic axis operations use three-way selection.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model CoulombDynamics.Frame CoulombDynamics.Leaf.Expr

section Numerals
variable {I : Type} (ρ : I → ℤ)
@[simp] theorem Expr.eval_2 : Expr.eval ρ 2 = 2 := rfl
@[simp] theorem Expr.eval_3 : Expr.eval ρ 3 = 3 := rfl
@[simp] theorem Expr.eval_4 : Expr.eval ρ 4 = 4 := rfl
@[simp] theorem Natural.value_0 : Natural.value ρ 0 = 0 := rfl
@[simp] theorem Natural.value_1 : Natural.value ρ 1 = 1 := rfl
@[simp] theorem Natural.value_2 : Natural.value ρ 2 = 2 := rfl
@[simp] theorem Natural.value_3 : Natural.value ρ 3 = 3 := rfl
@[simp] theorem Natural.value_4 : Natural.value ρ 4 = 4 := rfl
@[simp] theorem Fraction.value_2 : Fraction.value ρ 2 = 2 := by
  change Fraction.value ρ (Fraction.integer 2) = _
  simp
@[simp] theorem Fraction.value_3 : Fraction.value ρ 3 = 3 := by
  change Fraction.value ρ (Fraction.integer 3) = _
  simp
@[simp] theorem Fraction.value_4 : Fraction.value ρ 4 = 4 := by
  change Fraction.value ρ (Fraction.integer 4) = _
  simp
end Numerals

namespace XYZ

variable {I : Type} {d : ℕ}

abbrev Vec (I : Type) (d : ℕ := 3) := Fin d → Expr I

def read (ρ : I → ℤ) (v : Vec I d) : Fin d → ℤ := fun i => eval ρ (v i)

def add (u v : Vec I d) : Vec I d := fun i => u i + v i
def sub (u v : Vec I d) : Vec I d := fun i => u i - v i
def neg (u : Vec I d) : Vec I d := fun i => -u i
def out (u v : Vec I d) : Vec I d := fun i => u i + 2*v i

def square (u : Vec I) := u 0*u 0 + u 1*u 1 + u 2*u 2
def squareTwo (u : Vec I 2) := u 0*u 0 + u 1*u 1

def larger (x y : Natural I) := (Condition.leNat x y).nat y x

def radius (u : Vec I) :=
  larger (larger (Natural.abs (u 0)) (Natural.abs (u 1))) (Natural.abs (u 2))

def axis (u : Vec I) : Natural I :=
  (Condition.eqNat (Natural.abs (u 0)) (radius u)).nat 0
    ((Condition.eqNat (Natural.abs (u 1)) (radius u)).nat 1 2)

def pick (a : Natural I) (u : Vec I) :=
  (Condition.eqNat a 0).int (u 0) ((Condition.eqNat a 1).int (u 1) (u 2))

def omitAxis (a : Natural I) (u : Vec I) : Vec I 2 :=
  fun i => pick a (fun j => u (j.succAbove i))

def insertAxis (a : Natural I) (z : Expr I) (v : Vec I 2) : Vec I :=
  fun i => pick a (fun j => Fin.insertNth (α:=fun _ => Expr I) j z v i)

variable (ρ : I → ℤ)

@[simp] theorem read_add (u v : Vec I d) : read ρ (add u v) = read ρ u + read ρ v := rfl
@[simp] theorem read_sub (u v : Vec I d) : read ρ (sub u v) = read ρ u - read ρ v := by
  funext j
  exact eval_sub _ _ _
@[simp] theorem read_neg (u : Vec I d) : read ρ (neg u) = -read ρ u := rfl

@[simp] theorem read_out (u v : Vec I) : read ρ (out u v) = relativeOut (read ρ u) (read ρ v) := by
  funext j
  simp [read,out]

@[simp] theorem square_value (u : Vec I) :
    Fraction.value ρ (Fraction.integer (square u)) = Model.sq (read ρ u) := by
  simp [square,read,Model.sq,Fin.sum_univ_three,pow_two]

@[simp] theorem larger_value (x y : Natural I) :
    (larger x y).value ρ = max (x.value ρ) (y.value ρ) := by
  simp only [larger,Condition.value_nat,Condition.holds_leNat,max_def]

@[simp] theorem radius_value (u : Vec I) :
    (radius u).value ρ = boxRadius (read ρ u) := by
  simp only [radius,larger_value,Natural.value_abs]
  have h (i : Fin 3) := natAbs_le_boxRadius (read ρ u) i
  refine le_antisymm (max_le (max_le (h 0) (h 1)) (h 2)) ?_
  obtain ⟨i,hi⟩ := boxRadius_attained (read ρ u)
  rw [← hi]
  fin_cases i <;> simp [read]

@[simp] theorem axis_value (u : Vec I) :
    (axis u).value ρ = (firstAxis (read ρ u)).val := by
  simp only [axis,Condition.value_nat,Condition.holds_eqNat,radius_value,Natural.value_abs]
  let v := read ρ u
  change (if (v 0).natAbs = boxRadius v then 0 else
    if (v 1).natAbs = boxRadius v then 1 else 2) = (firstAxis v).val
  have h := firstAxis_spec v
  have h' := firstAxis_le v
  split
  next h0 => have := h' _ h0; omega
  next h0 =>
    have hn : firstAxis v ≠ 0 := fun he => h0 (he ▸ h)
    split
    next h1 => have := h' _ h1; omega
    next h1 =>
      have hn' : firstAxis v ≠ 1 := fun he => h1 (he ▸ h)
      omega

theorem pick_value {a : Natural I} {j : Fin 3} (ha : a.value ρ = j.val) (u : Vec I) :
    eval ρ (pick a u) = eval ρ (u j) := by
  simp only [pick,Condition.eval_int,Condition.holds_eqNat,ha]
  fin_cases j <;> rfl

theorem omit_value {a : Natural I} {j : Fin 3} (ha : a.value ρ = j.val) (u : Vec I) :
    read ρ (omitAxis a u) = read ρ u ∘ j.succAbove := by
  funext i
  exact pick_value ρ ha _

theorem insert_value {a : Natural I} {j : Fin 3} (ha : a.value ρ = j.val)
    (z : Expr I) (v : Vec I 2) :
    read ρ (insertAxis a z v) = Fin.insertNth (α:=fun _ => ℤ) j (eval ρ z) (read ρ v) := by
  funext i
  rw [read,insertAxis,pick_value ρ ha]
  rcases j.eq_self_or_eq_succAbove i with rfl|⟨k,rfl⟩ <;> simp [read]

end XYZ
end CoulombDynamics.Leaf
