module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Machine
public import CoulombDynamics.Leaf.Terms

/-!
# Input and output maps for integer registers

A wire is read as the integer zero or one. A computed integer is
converted back to a wire by testing strict positivity. This ignores the
sign bit on either encoding of zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Workspace.Network

namespace Expr

variable {D I : Type} [Fintype D] [Address D] [DecidableEq D] [Fintype I] [Address I] [DecidableEq I]
  {w k s : ℕ}

def bits (x : Bits D) : D → ℤ := fun i => (x i).val

omit [Fintype D] [DecidableEq D] [Address D] in
theorem small_bits (x : Bits D) (k : ℕ) : Small k (bits x) := by
  intro i
  rw [bits,Int.natAbs_natCast]
  exact (Nat.le_of_lt_succ (x i).isLt).trans (Nat.one_le_pow _ _ (by decide))

def wire (w : ℕ) (i : D) : Network D (Arithmetic.Z w) :=
  (fixed D 0).fork (chooseWord (bit i) (constant _ (digits w 1)) (constant _ 0))

omit [Address D] in
theorem wire_signed (hw : 0 < w) (i : D) (x : Bits D) :
    signedValue ((wire w i).run x) = bits x i := by
  let r := (fixed D 0).fork
    (chooseWord (bit i) (constant _ (digits w 1)) (constant _ 0))
  have hl : 1 < (2:ℕ)^w := Nat.one_lt_two_pow hw.ne'
  change signedValue (r.run x) = _
  change (↑(value ((chooseWord (bit i) (constant _ (digits w 1))
    (constant _ 0)).run x)) : ℤ) = (↑(x i).val : ℤ)
  rw [run_chooseWord,run_bit,run_constant,run_constant]
  generalize x i = b
  fin_cases b
  · simp
  · simp [Nat.mod_eq_of_lt hl]

omit [Address D] in
theorem wire_size (w : ℕ) (i : D) : (wire w i).size ≤ w^2+24*w+3 := by
  rw [wire,size_fork,size_fixed]
  apply (Nat.add_le_add_left (size_chooseWord _ _ _) _).trans
  simp only [size_bit,size_constant,Fintype.card_fin]
  omega

def positive (w : ℕ) : Network (Arithmetic.Z w) Unit :=
  ((constant _ 0).fork (route id)).thenNet (signedGe w) |>.negate

theorem signed_zero : signedValue (0 : Bits (Arithmetic.Z w)) = 0 := by
  have h : magnitude (0 : Bits (Arithmetic.Z w)) = 0 := rfl
  simp [signedValue,h,polarity]

theorem positive_run (x : Bits (Arithmetic.Z w)) :
    (positive w).run x () = if 1 ≤ signedValue x then 1 else 0 := by
  rw [positive,run_negate,run_thenNet,run_fork,run_constant,run_route,
    Function.comp_id,run_signedGe,signed_zero]
  split_ifs <;> first | rfl | omega

theorem positive_size (w : ℕ) :
    (positive w).size ≤ 169*w^2 + 1014*w + 289 := by
  simp only [positive,size_negate,size_thenNet,size_fork,size_constant,size_route,
    Arithmetic.Z,Signed,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  have h := size_signedGe w
  omega

def pack (w : ℕ) (p : I → Expr D) := batch (wire w) p
def sendBit (w : ℕ) (e : Expr I) := (e.build (selectField w)).thenNet (positive w)
def emit (w : ℕ) (p : D → Expr I) := assemble (fun i => sendBit w (p i))

omit [Address D] in
theorem pack_run (p : I → Expr D) (x : Bits D) (hw : 0 < w)
    (hp : ∀ i, (p i).weight < w) :
    read ((pack w p).run x) = transfer p (bits x) :=
  batch_eval _ _ _ _ (fun i => wire_signed hw i x) (small_bits x 0) (by simpa using hp)

omit [Address I] in
theorem sendBit_run (e : Expr I) (x : Bits (Bank I w)) (h : Small k (read x))
    (hw : (k+1)*e.weight < w) :
    (sendBit w e).run x () = if 1 ≤ eval (read x) e then 1 else 0 := by
  rw [sendBit,run_thenNet,positive_run,
    build_eval (selectField w) (read x) x (fun _ => rfl) h e hw]

omit [Address I] in
theorem emit_run (p : D → Expr I) (x : Bits (Bank I w)) (h : Small k (read x))
    (hw : ∀ i, (k+1)*(p i).weight < w) (i : D) :
    (emit w p).run x i = if 1 ≤ eval (read x) (p i) then 1 else 0 := by
  rw [emit,assemble_run,sendBit_run _ _ h (hw i)]

def packCost (i w s : ℕ) := batchCost i w (w^2+24*w+3) s
def bitCost (w s : ℕ) := s * nodeCost w (1+w) + (169*w^2+1014*w+289) + (1+w)
def emitCost (d w s : ℕ) := d * (bitCost w s + d + 3)

omit [Address D] in
theorem pack_size (w : ℕ) (p : I → Expr D) (hp : ∀ i, (p i).weight ≤ s) :
    (pack w p).size ≤ packCost (Fintype.card I) w s :=
  batch_size _ _ (wire_size w) hp

omit [Address I] in
theorem sendBit_size (w : ℕ) (e : Expr I) (he : e.weight ≤ s) :
    (sendBit w e).size ≤ bitCost w s := by
  have h := build_size (selectField (I:=I) w) (t:=1+w)
    (fun i => by simp [selectField,Arithmetic.Z,Signed]) e
  rw [sendBit,size_thenNet,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  exact Nat.add_le_add_right (Nat.add_le_add (h.trans (Nat.mul_le_mul_right _ he))
    (positive_size w)) _

omit [Address I] in
theorem emit_size (w : ℕ) (p : D → Expr I) (hp : ∀ i, (p i).weight ≤ s) :
    (emit w p).size ≤ emitCost (Fintype.card D) w s :=
  assemble_size _ (fun i => sendBit_size _ _ (hp i))

end Expr
end CoulombDynamics.Leaf
