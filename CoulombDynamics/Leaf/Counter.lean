module

public import CoulombDynamics.Execution.Encoding
public import CoulombDynamics.Frame.Budget

/-!
# A single signal register for an ordered product

The counter advances only between calls and is never a control.
The induction tracks the support of its value before wraparound.
Lists are in matrix multiplication order, with the first call last.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution

variable {ι σ : Type*}

/-- A clean signal block with fixed input and output signal. -/
def block (s₀ : σ) (V : Matrix (ι × σ) (ι × σ) ℂ) : Matrix ι ι ℂ :=
  V.submatrix (fun i => (i,s₀)) (fun i => (i,s₀))

@[simp] theorem block_apply (s₀ : σ) (V : Matrix (ι × σ) (ι × σ) ℂ) (i j : ι) :
    block s₀ V i j = V (i,s₀) (j,s₀) := rfl

@[simp] theorem block_one [DecidableEq ι] [DecidableEq σ] (s₀ : σ) :
    block s₀ (1 : Matrix (ι × σ) (ι × σ) ℂ) = 1 := by
  ext i j
  simp [Matrix.one_apply]

@[simp] theorem block_adjoint (s₀ : σ) (V : Matrix (ι × σ) (ι × σ) ℂ) :
    block s₀ Vᴴ = (block s₀ V)ᴴ := rfl

def signalInput (ι : Type*) (s₀ : σ) : ι ↪ ι × σ :=
  ⟨fun i => (i,s₀), fun _ _ h => congrArg Prod.fst h⟩

theorem block_encode [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (s₀ : σ) (V : Matrix (ι × σ) (ι × σ) ℂ) :
    (encode (signalInput ι s₀))ᴴ * V * encode (signalInput ι s₀) = block s₀ V := by
  ext i j
  simp [Matrix.mul_apply, signalInput]
  rfl

namespace Counter

variable {r : ℕ} [NeZero r] [DecidableEq σ] (s₀ : σ)

def increment (ι : Type*) (s₀ : σ) (r : ℕ) [NeZero r] :
    Equiv.Perm ((ι × σ) × Fin r) where
  toFun x := (x.1, if x.1.2 = s₀ then x.2 else x.2 + 1)
  invFun x := (x.1, if x.1.2 = s₀ then x.2 else x.2 - 1)
  left_inv := by rintro ⟨⟨i,s⟩,c⟩; by_cases h : s = s₀ <;> simp [h]
  right_inv := by rintro ⟨⟨i,s⟩,c⟩; by_cases h : s = s₀ <;> simp [h]

variable [Fintype ι] [Fintype σ] [DecidableEq ι]

abbrev Call (ι σ : Type*) := Matrix (ι × σ) (ι × σ) ℂ
abbrev Joint (ι σ : Type*) (r : ℕ) := Matrix ((ι × σ) × Fin r) ((ι × σ) × Fin r) ℂ

def advance (r : ℕ) [NeZero r] : Joint ι σ r :=
  encode (increment ι s₀ r).toEmbedding

def call (r : ℕ) (V : Call ι σ) : Joint ι σ r := blockDiagonal fun _ => V

/-- Evaluation with one extra increment at the output. -/
def counted (r : ℕ) [NeZero r] : List (Call ι σ) → Joint ι σ r
  | [] => 1
  | V :: Vs => advance s₀ r * (call r V * counted r Vs)

/-- Physical circuit with no increment after the final call. -/
def compressed (r : ℕ) [NeZero r] : List (Call ι σ) → Joint ι σ r
  | [] => 1
  | V :: Vs => call r V * counted s₀ r Vs

omit [NeZero r] [DecidableEq σ] [DecidableEq ι] in
theorem call_mul (V : Call ι σ) (A : Joint ι σ r) (x : ι × σ) (c : Fin r)
    (y : (ι × σ) × Fin r) :
    (call r V * A) (x,c) y = ∑ z, V x z * A (z,c) y := by
  simp [call, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]

theorem advance_mul (A : Joint ι σ r) (x : ι × σ) (c : Fin r)
    (y : (ι × σ) × Fin r) :
    (advance (ι := ι) s₀ r * A) (x,c) y = A (x, if x.2 = s₀ then c else c-1) y := by
  rw [advance, Matrix.mul_apply]
  simp only [encode_apply, Equiv.coe_toEmbedding, ← Equiv.symm_apply_eq, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- Before wraparound the counter cannot exceed the number of calls. -/
theorem support (Vs : List (Call ι σ)) (x y : ι × σ) (c : Fin r)
    (hc : Vs.length < c.val) : counted s₀ r Vs (x,c) (y,0) = 0 := by
  induction Vs generalizing x c with
  | nil =>
    have hn : c ≠ 0 := by intro h; simp [h] at hc
    simp [counted, hn]
  | cons V Vs ih =>
    rw [counted, advance_mul, call_mul]
    apply Finset.sum_eq_zero
    intro z _
    rw [ih, mul_zero]
    simp only [List.length_cons] at hc
    split
    · omega
    · have hn : c ≠ 0 := by intro h; simp [h] at hc
      rw [Fin.val_sub_one_of_ne_zero hn]
      omega

theorem last_value : ((0 : Fin r) - 1).val + 1 = r := by
  let c := (0 : Fin r) - 1
  have h : c.val + 1 ≥ r := by
    by_contra! h
    have hh := Fin.val_add_one_of_lt' h
    rw [show c + 1 = 0 by unfold c; simp, Fin.val_zero] at hh
    omega
  exact le_antisymm c.isLt h

omit [DecidableEq ι] in
theorem call_clean (V : Call ι σ) (A : Joint ι σ r) (B : Matrix ι ι ℂ)
    (h : ∀ i s j, A ((i,s),0) ((j,s₀),0) = if s = s₀ then B i j else 0)
    (i j : ι) :
    (call r V * A) ((i,s₀),0) ((j,s₀),0) = (block s₀ V * B) i j := by
  rw [call_mul, Matrix.mul_apply]
  simp [Fintype.sum_prod_type, h]

theorem counted_clean (Vs : List (Call ι σ)) (h : Vs.length < r) (i : ι) (s : σ) (j : ι) :
    counted s₀ r Vs ((i,s),0) ((j,s₀),0) =
      if s = s₀ then (Vs.map (block s₀)).prod i j else 0 := by
  induction Vs generalizing i s j with
  | nil =>
    by_cases hs : s = s₀ <;> simp [counted, hs, Matrix.one_apply]
  | cons V Vs ih =>
    simp only [List.length_cons] at h
    rw [counted, advance_mul]
    by_cases hs : s = s₀
    · subst s
      simpa only [ite_true, List.map_cons, List.prod_cons] using
        call_clean s₀ V (counted s₀ r Vs) _ (ih (by omega)) i j
    · simp only [hs, ite_false]
      rw [call_mul]
      apply Finset.sum_eq_zero
      intro z _
      rw [support, mul_zero]
      have := last_value (r := r)
      omega

/-- Equation (counter), including the empty product. -/
theorem compressed_block (Vs : List (Call ι σ)) (h : Vs.length ≤ r) :
    block s₀ (block (0 : Fin r) (compressed s₀ r Vs)) = (Vs.map (block s₀)).prod := by
  cases Vs with
  | nil => simp [compressed]
  | cons V Vs =>
    simp only [List.length_cons] at h
    ext i j
    exact call_clean s₀ V (counted s₀ r Vs) _ (counted_clean s₀ Vs h) i j

theorem compressed_adjoint (Vs : List (Call ι σ)) (h : Vs.length ≤ r) :
    block s₀ (block (0 : Fin r) (compressed s₀ r Vs)ᴴ) = (Vs.map (block s₀)).prodᴴ := by
  rw [block_adjoint, block_adjoint, compressed_block _ _ h]

theorem compressed_padded (Vs : List (Call ι σ)) (p : ℕ) (h : Vs.length + p ≤ r) :
    block s₀ (block (0 : Fin r) (compressed s₀ r (Vs ++ List.replicate p 1))) =
      (Vs.map (block s₀)).prod := by
  rw [compressed_block _ _ (by simpa using h)]
  simp

theorem bit_capacity (p : ℕ) : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by decide) _

theorem advance_unitary : (advance (ι := ι) s₀ r)ᴴ * advance s₀ r = 1 :=
  encode_isometry _

omit [NeZero r] in
theorem call_unitary (V : Call ι σ) (hV : Vᴴ * V = 1) :
    (call r V)ᴴ * call r V = 1 := by
  rw [call, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp only [hV]
  exact blockDiagonal_one

theorem counted_unitary (Vs : List (Call ι σ)) (hV : ∀ V ∈ Vs, Vᴴ * V = 1) :
    (counted s₀ r Vs)ᴴ * counted s₀ r Vs = 1 := by
  induction Vs with
  | nil => simp [counted]
  | cons V Vs ih =>
    have h₀ := call_unitary (r := r) V (hV _ List.mem_cons_self)
    have h₁ := ih (fun W h => hV W (List.mem_cons_of_mem _ h))
    rw [counted, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (advance s₀ r)ᴴ,
      advance_unitary, one_mul, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (call r V)ᴴ, h₀, one_mul, h₁]

theorem compressed_unitary (Vs : List (Call ι σ)) (hV : ∀ V ∈ Vs, Vᴴ * V = 1) :
    (compressed s₀ r Vs)ᴴ * compressed s₀ r Vs = 1 := by
  cases Vs with
  | nil => simp [compressed]
  | cons V Vs =>
    have h₀ := call_unitary (r := r) V (hV _ List.mem_cons_self)
    rw [compressed, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (call r V)ᴴ,
      h₀, one_mul, counted_unitary s₀ Vs (fun W h => hV W (List.mem_cons_of_mem _ h))]

/-- External order and time registers are never used as count registers. -/
theorem controlled_block {α : Type*} [DecidableEq α] (Vs : α → List (Call ι σ))
    (h : ∀ a, (Vs a).length ≤ r) :
    (blockDiagonal fun a => compressed s₀ r (Vs a)).submatrix
      (fun x : ι × α => (((x.1,s₀),0),x.2)) (fun x : ι × α => (((x.1,s₀),0),x.2)) =
      blockDiagonal fun a => ((Vs a).map (block s₀)).prod := by
  ext ⟨x,a⟩ ⟨y,b⟩
  rw [submatrix_apply, blockDiagonal_apply, blockDiagonal_apply,
    ← compressed_block s₀ (Vs a) (h a)]
  rfl

end Counter
end CoulombDynamics.Leaf
