module

public import CoulombDynamics.Workspace.Compare
public import CoulombDynamics.Workspace.Divide
public import CoulombDynamics.Workspace.Root

/-!
# Total integer operations for path calculations

An expression is evaluated on sign-magnitude words. Quotient and root
operate on magnitudes. Division by zero is defined on every bit string
so failed addresses require no promise about intermediate arithmetic.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Workspace.Network

namespace Arithmetic

abbrev Z (w : ℕ) := Workspace.Signed w
abbrev ZZ (w : ℕ) := Workspace.SignedPair w
abbrev Four (w : ℕ) := ZZ w ⊕ ZZ w

variable {w : ℕ}

def cost (w : ℕ) := 10000 * (w^4 + w^3 + w^2 + w + 1)

def quotient (w : ℕ) : Network (ZZ w) (Z w) :=
  let test := ((route (Sum.inr ∘ Sum.inr)).fork (constant _ 0)).thenNet (equal w)
  (fixed _ 0).fork (chooseWord test (constant _ 0) ((absPair w).thenNet (Network.div w)))

def root (w : ℕ) : Network (Z w) (Z w) :=
  (fixed _ 0).fork ((route Sum.inr).thenNet (Network.sqrt w))

def branch (w : ℕ) : Network (Four w) (Z w) :=
  let b := (route Sum.inl).thenNet (signedGe w)
  let s (i : ℕ) : Four w := if i = 0 then .inr (.inl (.inl ())) else .inr (.inr (.inl ()))
  (chooseBit b (bit (s 0)) (bit (s 1))).fork
    (chooseWord b (route (Sum.inr ∘ Sum.inl ∘ Sum.inr)) (route (Sum.inr ∘ Sum.inr ∘ Sum.inr)))

theorem unsigned (x : Workspace.Word w) :
    signedValue (Sum.elim (fun _ => 0) x) = value x := by
  change polarity 0 (value x) = _
  simp [polarity]

theorem quotient_eval (x y : Bits (Z w)) :
    signedValue ((quotient w).run (Sum.elim x y)) =
      (↑((signedValue x).natAbs / (signedValue y).natAbs : ℕ) : ℤ) := by
  simp only [quotient, run_fork, run_chooseWord, run_thenNet,
    run_route, run_constant, run_absPair, run_equal, natAbs_signedValue]
  change (↑(value (if (if magnitude y = 0 then 1 else 0 : Bit) = 1 then 0
    else (Network.div w).run (Sum.elim (magnitude x) (magnitude y)))) : ℤ) = _
  by_cases h : magnitude y = 0
  · simp [h]
  · have hp : 0 < value (magnitude y) := Nat.pos_of_ne_zero
      (fun he => h (value_injective w (by simpa using he)))
    simp [h, value_div _ _ hp]

theorem root_eval (x : Bits (Z w)) :
    signedValue ((root w).run x) = (↑(Nat.sqrt (signedValue x).natAbs) : ℤ) := by
  change (↑(value ((Network.sqrt w).run (magnitude x))) : ℤ) = _
  rw [value_sqrt, natAbs_signedValue]

theorem branch_eval (x y u v : Bits (Z w)) :
    (branch w).run (Sum.elim (Sum.elim x y) (Sum.elim u v)) =
      if signedValue y ≤ signedValue x then u else v := by
  have h : Sum.elim (Sum.elim x y) (Sum.elim u v) ∘ Sum.inl = Sum.elim x y := rfl
  funext j
  rcases j with ⟨⟩|i <;> by_cases he : signedValue y ≤ signedValue x <;>
    simp only [branch, run_fork, Sum.elim_inl, Sum.elim_inr, run_chooseBit, run_bit,
      run_chooseWord, run_thenNet, run_route, h, run_signedGe, he, ite_true, ite_false,
      zero_ne_one] <;> rfl

theorem quotient_size (w : ℕ) : (quotient w).size ≤ cost w := by
  unfold quotient
  rw [size_fork]
  apply (Nat.add_le_add_left (size_chooseWord _ _ _) _).trans
  simp only [size_thenNet, size_fork, size_fixed, size_route, size_constant,
    size_absPair, Pair, Fintype.card_sum, Fintype.card_fin]
  have h₁ := size_equal w
  have h₂ := size_div w
  unfold cost
  omega

theorem root_size (w : ℕ) : (root w).size ≤ cost w := by
  simp only [root, cost, size_fork, size_fixed, size_thenNet, size_route, Fintype.card_fin]
  have h := size_sqrt w
  omega

theorem branch_size (w : ℕ) : (branch w).size ≤ cost w := by
  unfold branch
  rw [size_fork]
  apply (Nat.add_le_add_left (size_chooseWord _ _ _) _).trans
  simp only [size_thenNet, size_chooseBit, size_bit, size_route,
    SignedPair, Signed, ZZ, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  have h := size_signedGe w
  unfold cost
  omega

end Arithmetic
end CoulombDynamics.Leaf
